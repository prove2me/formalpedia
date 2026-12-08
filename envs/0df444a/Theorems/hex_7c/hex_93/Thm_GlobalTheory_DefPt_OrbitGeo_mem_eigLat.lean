-- Prove2me | Theorems.hex_7c.hex_93.Thm_GlobalTheory_DefPt_OrbitGeo_mem_eigLat
-- name    : GlobalTheory.DefPt.OrbitGeo.mem_eigLat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T21:32:14.513295+00:00
-- url     : https://prove2.me/theorems/7c93f005-e70d-5e5c-b40d-a5fd971ff559
-- title:
--   Orbit Geo: mem eig Lat
-- statement:
--   The Orbit Geo construction uses the mem eig Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMoveEigenlatticeSlopeDefinite.lean#L338-L342
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMoveEigenlatticeSlopeDefinite.lean#L338-L342

import Mathlib
import Definitions.hex_f4.hex_31.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EigLatLe
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_af.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_SpMapAlgHomId
import Definitions.hex_65.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeOrbitProjectorEigen
import Definitions.hex_22.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupIndepRangeInc
import Definitions.hex_0a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspOnRestrict
import Definitions.hex_fb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelActionPreservesIntegralCuspForms
import Definitions.hex_b7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemSuppOnIffIdemMulOfNatural
import Definitions.hex_16.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenImmersionOfSection
import Definitions.hex_13.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueFramedPointMoveUniversalTriple
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelActionMemCuspForms
import Definitions.hex_91.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMoveEigenlatticeSlopeDefinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefPt GlobalTheory.DefPt.OrbitGeo
open CategoryTheory NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.DefPt ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open scoped Matrix Classical
variable {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
  {G : Type} [Group G] {lev : G → (Dw.La →ₗ[𝓞 D.host.E] Dw.La) × (Dw.La →ₗ[𝓞 D.host.E] Dw.La)}
  {r : ℕ} {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r} {ξ : ℝ} {a : (D.host.E →+* ℂ) × ℕ → ℕ} {n : ℕ}
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.DefPt.OrbitGeo.mem_eigLat (hC : DefCase U ξ) (hL : ActLev (Xo := Xo) c lev) (hD : Dom a n) (χ : G →* (c.F)ˣ)
    (v : cuspW Xo c U (wtZ a n)) : v ∈ eigLat U lev χ (wtZ a n) ↔
      v ∈ latW U (wtZ a n) ∧ ∀ g, rep hC hL hD g v = (χ g : c.F) • v := by sorry
