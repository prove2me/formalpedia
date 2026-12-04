-- Prove2me | Theorems.hex_a2.hex_7b.Thm_GlobalTheory_Mem_Col2_ChartLevel_redHom_coe
-- name    : GlobalTheory.Mem.Col2.ChartLevel.redHom_coe
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T07:18:23.549753+00:00
-- url     : https://prove2.me/theorems/a27b76a1-3dff-57e2-986f-652416e02fe6
-- title:
--   Chart Level: red Hom coe
-- statement:
--   The Chart Level construction uses the red Hom coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValLtOfRedM.lean#L150-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValLtOfRedM.lean#L150-L153

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_bf.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValDetSubOneLt
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_5e.hex_1a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_LevelSubgroupFiniteAdelicStandard
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_bc.hex_be.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelvsplit
import Definitions.hex_43.hex_8d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitIntLoc
import Definitions.hex_d6.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValLtOfRedM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.ChartLevel
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Formalism.UG.P Formalism.L2.Forms Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))} {gp : Fin 2 → ℕ}

theorem GlobalTheory.Mem.Col2.ChartLevel.redHom_coe (G : GLoc F E σ gp) (j : Fin 2) (v : HeightOneSpectrum (𝓞 F)) (h : (gp j : 𝓞 F) ∈ v.asIdeal)
    (J : Matrix (Fin n) (Fin n) E) {Lb : Submodule (𝓞 E) (Fin n → E)}
    (hL : latS (F := F) (v.adicCompletion F) (intV E v) Lb = Formalism.UG.stdLat (intV E v)) (x : levelVL σ J v Lb) :
    (redHom G j v h J hL x).1 = redM F v (G.mat j v h 1 x.1) := by sorry
