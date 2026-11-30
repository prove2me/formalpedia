-- Prove2me | Theorems.hex_57.hex_da.Thm_P2M_Formalism_L2_LocGap_Gal__Q_cyc_of_9c5c70f064fb
-- name    : P2M_Formalism_L2_LocGap_Gal__Q_cyc_of_9c5c70f064fb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:55:24.039186+00:00
-- url     : https://prove2.me/theorems/57da688c-9302-4425-ada4-e71dcfd25ac7
-- title:
--   P2 M Formalism L2 Loc Gap Gal  Q cyc of 9c5c70f064fb: P2 M Formalism L2 Loc Gap Gal  Q cyc of 9c5c70f064fb
-- statement:
--   The P2 M Formalism L2 Loc Gap Gal  Q cyc of 9c5c70f064fb construction uses the P2 M Formalism L2 Loc Gap Gal  Q cyc of 9c5c70f064fb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/AddValuationAlgebraMapPadicIntUnitEqZero.lean#L62-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/AddValuationAlgebraMapPadicIntUnitEqZero.lean#L62-L67

import Mathlib
import Definitions.hex_dd.hex_21.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalUnramifiedSubfield
import Definitions.hex_c9.hex_a4.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_AddValuationAlgebraMapPadicIntUnitEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.LocGap Formalism.L2.LocGap.Gal
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.DiscreteGroups Filter Topology
open scoped Classical
variable {l : ℕ} [Fact l.Prime]

theorem P2M_Formalism_L2_LocGap_Gal__Q_cyc_of_9c5c70f064fb (χ' : GQ l →* ℚ_[l]ˣ)
    (h : ∀ g : GQ l, (χ' g : ℚ_[l]) = ((cyclotomicCharacter (Om l) l g.toRingEquiv : ℤ_[l]) : ℚ_[l]))
    (g : GQ l) (m : ℕ) (ζ : Om l) (hζ : ζ ^ (l ^ m) = 1) :
    ∃ a : ℕ, ‖(χ' g : ℚ_[l]) - (a : ℚ_[l])‖ ≤ (l : ℝ) ^ (-(m : ℤ)) ∧ g ζ = ζ ^ a := by sorry

alias «Formalism».«L2».«LocGap».«Gal».«χQ_cyc_of» := P2M_Formalism_L2_LocGap_Gal__Q_cyc_of_9c5c70f064fb
