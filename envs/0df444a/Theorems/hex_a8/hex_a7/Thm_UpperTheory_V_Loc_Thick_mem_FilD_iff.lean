-- Prove2me | Theorems.hex_a8.hex_a7.Thm_UpperTheory_V_Loc_Thick_mem_FilD_iff
-- name    : UpperTheory.V.Loc.Thick.mem_FilD_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:40:52.757484+00:00
-- url     : https://prove2.me/theorems/a8a776a0-4725-54b7-9f89-612465016443
-- title:
--   Thick: mem Fil D iff
-- statement:
--   The Thick construction uses the mem Fil D iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TypeDeformPer.lean#L52-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TypeDeformPer.lean#L52-L71

import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_7e.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformAlg
import Definitions.hex_49.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrIff
import Definitions.hex_6b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoRightExact
import Definitions.hex_35.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictCrystallineDeRhamFiniteExt
import Definitions.hex_fe.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformPer
import Theorems.hex_60.hex_80.Thm_GlobalTheory_MemLoc_TiedUnif_mem_FilD_iff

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

theorem UpperTheory.V.Loc.Thick.mem_FilD_iff (K : FinExt l) (ρ : Representation A ↥(GK K) V) (a : ℤ) (y : V ⊗[ℚ_[l]] Bdr l) :
    y ∈ FilD (GK K).subtype ρ a ↔
      y ∈ DdR ((PP l).PD K) (resCoef ℚ_[l] ρ) ⊓ FilV ((PP l).PD K) (LL := ℚ_[l]) (V := V) a := by sorry
