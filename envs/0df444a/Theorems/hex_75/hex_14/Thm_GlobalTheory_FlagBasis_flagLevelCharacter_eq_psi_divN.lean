-- Prove2me | Theorems.hex_75.hex_14.Thm_GlobalTheory_FlagBasis_flagLevelCharacter_eq_psi_divN
-- name    : GlobalTheory.FlagBasis.flagLevelCharacter_eq_psi_divN
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:29:34.915538+00:00
-- url     : https://prove2.me/theorems/75147da8-392d-5b32-a748-c9944a3a9f44
-- title:
--   Flag Basis: flag Level Character eq psi div N
-- statement:
--   The Flag Basis construction uses the flag Level Character eq psi div N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlagLevelCharacterEqPsiDivN.lean#L77-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlagLevelCharacterEqPsiDivN.lean#L77-L79

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Theorems.hex_c8.hex_51.Thm_Formalism_L2_SG_Pf_unitaryCongruence_flagLevelCharacter_eq_psi_divN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
open GlobalTheory GlobalTheory.FlagBasis

theorem GlobalTheory.FlagBasis.flagLevelCharacter_eq_psi_divN (I : AutInst) (psiEf : I.E ⊗[I.F] Af I.F → ℂ) (g : ℕ) {ρ k : ℕ} (e0 f0 : Fin ρ → VA I) (z0 : VA I)
    (bw bwd : Fin k → VA I) (x : I.Gf) :
    chi2f I psiEf g e0 f0 z0 bw bwd x = psiEf (divN I g (chiArg I e0 f0 z0 bw bwd x)) := by sorry
