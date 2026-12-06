-- Prove2me | Theorems.hex_d3.hex_9a.Thm_GlobalTheory_TwU_DatLoc_invOn
-- name    : GlobalTheory.TwU.DatLoc.invOn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:57:50.512881+00:00
-- url     : https://prove2.me/theorems/d39a8502-0ec6-5cf3-b30e-d4d0be12f2a9
-- title:
--   Dat Loc: inv On
-- statement:
--   The Dat Loc construction uses the inv On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/NatCastMemOfPlace.lean#L144-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/NatCastMemOfPlace.lean#L144-L155

import Mathlib
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwU
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {a b : ℕ} {SS : Finset (HeightOneSpectrum (𝓞 D.host.E))} {cl : ℕ}
  {N : Submodule (𝓞 D.host.E) (Fin a → D.host.E)} {N' : Submodule (𝓞 D.host.E) (Fin b → D.host.E)}

theorem GlobalTheory.TwU.DatLoc.invOn {Ξ : Formalism.L2.Col.HomE D.host.E a b → ℂ} (h : DatLoc D cc SS cl N N' Ξ) {ι : Type} [Fintype ι]
    (emb : ι → D.host.E →+* ℂ) (δ : ℂ) (hinj : Function.Injective (embH (a := a) (b := b) emb δ)) :
    InvOn (AC emb δ (aaOf D cc) SS N N' cl) (BC emb δ (aaOf D cc) SS N N' cl) (onV emb δ Ξ) := by sorry
