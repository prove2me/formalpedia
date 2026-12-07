-- Prove2me | Theorems.hex_4f.hex_69.Thm_UpperTheory_card_selmer_mul_card_boundary_le_card_selmerMatrix
-- name    : UpperTheory.card_selmer_mul_card_boundary_le_card_selmerMatrix
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:59:55.398918+00:00
-- url     : https://prove2.me/theorems/4f69b77a-c85a-5551-9f85-7ef0fad1763e
-- title:
--   Upper Theory: card selmer mul card boundary le card selmer Matrix
-- statement:
--   The Upper Theory construction uses the card selmer mul card boundary le card selmer Matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SelmerModuleFiniteness/CardSelmerMulCardBoundaryLeCardSelmerMatrix.lean#L186-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SelmerModuleFiniteness/CardSelmerMulCardBoundaryLeCardSelmerMatrix.lean#L186-L238

import Definitions.hex_8f.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_OdKill
import Definitions.hex_d9.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_AdicLC
import Definitions.hex_63.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_FinAm
import Definitions.hex_63.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SelmerModuleFiniteness_CardSelmerMulCardBoundaryLeCardSelmerMatrix
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter ReciprocityTheory.Gal UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa UpperTheory.V.Pa.B2

theorem UpperTheory.card_selmer_mul_card_boundary_le_card_selmerMatrix :
    ∀ (l : ℕ) [Fact l.Prime] (L : Loc) (G G0 : Glob l L) (h : G.Hom G0) (n : ℕ) (x : NP G0.frame n) (e : ℕ) (D : Dat x.A (plOf G)), l ≠ 2 → IsOd h x (x.Am e) D → (SelM h x (x.Am e)).Finite → Nat.card D.Sel * (BdM h x (x.Am e)).ncard ≤ (SelM h x (x.Am e)).ncard := by sorry
