-- Prove2me | Theorems.hex_85.hex_c3.Thm_MassDataIdxRes_arith_of_loc
-- name    : MassDataIdxRes.arith_of_loc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:51:57.549643+00:00
-- url     : https://prove2.me/theorems/85c33355-ad34-52bc-a4cb-99b7676fb9fb
-- title:
--   Mass Data Idx Res: arith of loc
-- statement:
--   The Mass Data Idx Res construction uses the arith of loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/LocDegOneBelow.lean#L67-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/LocDegOneBelow.lean#L67-L90

import Mathlib
import Definitions.hex_68.hex_cb.Def_ReciprocityTheory_GaloisValuations_ArithOfA
import Definitions.hex_2f.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ValNatCastOf
import Definitions.hex_a3.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LocDegOneBelow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxRes
open NumberField IsDedekindDomain Ideal
variable {F : Type} [Field F] [NumberField F]

theorem MassDataIdxRes.arith_of_loc (l : ℕ) [hl : Fact l.Prime] (p : HeightOneSpectrum (𝓞 F))
    (hp : ((l : ℕ) : 𝓞 F) ∈ p.asIdeal) (he : p.asIdeal.ramificationIdx ℤ = 1)
    (hf : p.asIdeal.inertiaDeg ℤ = 1) :
    Nat.card (𝓞 F ⧸ p.asIdeal) = l ∧ ((l : ℕ) : 𝓞 F) ∉ p.asIdeal ^ 2 := by sorry
