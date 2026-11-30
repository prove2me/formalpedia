-- Prove2me | Theorems.hex_ba.hex_3e.Thm_P2M_PositivityTheory_RgUd_T_Nil_Asm_piZ_lin__6cd6257b3e24
-- name    : P2M_PositivityTheory_RgUd_T_Nil_Asm_piZ_lin__6cd6257b3e24
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:50:19.613461+00:00
-- url     : https://prove2.me/theorems/ba3e5721-391c-57c9-ba61-1fac78b96009
-- title:
--   P2 M Positivity Theory Rg Ud T Nil Asm pi Z lin  6cd6257b3e24: P2 M Positivity Theory Rg Ud T Nil Asm pi Z lin  6cd6257b3e24
-- statement:
--   The P2 M Positivity Theory Rg Ud T Nil Asm pi Z lin  6cd6257b3e24 construction uses the P2 M Positivity Theory Rg Ud T Nil Asm pi Z lin  6cd6257b3e24 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/NilpotentHypotheses/TrNondeg.lean#L67-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/NilpotentHypotheses/TrNondeg.lean#L67-L111

import Definitions.hex_0d.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_BaseP
import Definitions.hex_52.hex_86.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_NilpotentHypotheses_TrNondeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Asm
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_PositivityTheory_RgUd_T_Nil_Asm_piZ_lin__6cd6257b3e24 [CharZero k] {n : ℕ} (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (hZ : CR Z) :
    ∃ L : Matrix (Fin n) (Fin n) k →ₗ[k] Matrix (Fin n) (Fin n) k,
      (∀ x, piZ Z x = L x) ∧ (∀ x, L x ∈ Z) ∧ (∀ x, qZ Z (L x) = qZ Z x) ∧ ∀ c ∈ Z, L c = c := by sorry

alias «PositivityTheory».«RgUd».«T».«Nil».«Asm».«piZ_lin'» := P2M_PositivityTheory_RgUd_T_Nil_Asm_piZ_lin__6cd6257b3e24
