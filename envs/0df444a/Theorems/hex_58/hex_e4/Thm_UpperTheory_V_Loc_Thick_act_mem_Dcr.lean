-- Prove2me | Theorems.hex_58.hex_e4.Thm_UpperTheory_V_Loc_Thick_act_mem_Dcr
-- name    : UpperTheory.V.Loc.Thick.act_mem_Dcr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:40:29.36595+00:00
-- url     : https://prove2.me/theorems/58e483fe-af59-519e-a6af-c238e67868a4
-- title:
--   Thick: act mem Dcr
-- statement:
--   The Thick construction uses the act mem Dcr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TypeDeformPer.lean#L73-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TypeDeformPer.lean#L73-L83

import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_7e.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformAlg
import Definitions.hex_49.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrIff
import Definitions.hex_6b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoRightExact
import Definitions.hex_35.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictCrystallineDeRhamFiniteExt
import Definitions.hex_fe.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformPer
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Module UpperTheory.V.Loc
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.Thick
variable {l : ℕ} [Fact l.Prime]
variable {G A V : Type} [Group G] [CommRing A] [Algebra ℚ_[l] A] [AddCommGroup V] [Module A V] [Module ℚ_[l] V]
  [IsScalarTower ℚ_[l] A V]

theorem UpperTheory.V.Loc.Thick.act_mem_Dcr {K L : FinExt l} (h : K.1 ≤ L.1) (hn : ((GK L).subgroupOf (GK K)).Normal)
    (ρ : Representation A ↥(GK K) V) (γ : ↥(GK K)) {y : V ⊗[ℚ_[l]] Bcr l}
    (hy : y ∈ Dcr (GK L).subtype (ρ.comp (incl h) : Representation A ↥(GK L) V)) :
    actC (GK K).subtype ρ γ y ∈ Dcr (GK L).subtype (ρ.comp (incl h) : Representation A ↥(GK L) V) := by sorry
