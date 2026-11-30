-- Prove2me | Theorems.hex_7f.hex_9a.Thm_PositivityTheory_RgUd_T_Desc_Asm_isNilpotent_pow_sub
-- name    : PositivityTheory.RgUd.T.Desc.Asm.isNilpotent_pow_sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:50:09.291453+00:00
-- url     : https://prove2.me/theorems/7f9adb38-6f29-5044-ab71-9a581f816eff
-- title:
--   Asm: is Nilpotent pow sub
-- statement:
--   The Asm construction uses the is Nilpotent pow sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/Descent/NilpotentPowers/IsNilpotentPowSub.lean#L74-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/Descent/NilpotentPowers/IsNilpotentPowSub.lean#L74-L83

import Definitions.hex_05.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVan
import Definitions.hex_6e.hex_37.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsRestSide
import Definitions.hex_6f.hex_bf.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_NilpotentPowers_IsNilpotentPowSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial ValuativeRel
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc PositivityTheory.RgUd.T.Desc.Asm
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem PositivityTheory.RgUd.T.Desc.Asm.isNilpotent_pow_sub {x y : Matrix (Fin n) (Fin n) k} (hc : Commute x y) (h : IsNilpotent (x - y)) (j : ℕ) :
    IsNilpotent (x ^ j - y ^ j) := by sorry
