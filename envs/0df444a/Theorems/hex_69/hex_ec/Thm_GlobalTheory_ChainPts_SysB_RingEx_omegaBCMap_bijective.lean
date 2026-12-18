-- Prove2me | Theorems.hex_69.hex_ec.Thm_GlobalTheory_ChainPts_SysB_RingEx_omegaBCMap_bijective
-- name    : GlobalTheory.ChainPts.SysB.RingEx.omegaBCMap_bijective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T00:42:43.769221+00:00
-- url     : https://prove2.me/theorems/69ec0f99-9482-5dce-b18e-90517664ef1c
-- title:
--   Ring Ex: omega BCMap bijective
-- statement:
--   The Ring Ex construction uses the omega BCMap bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyRChainOfIsUnit.lean#L18-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyRChainOfIsUnit.lean#L18-L81

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_77.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBaseChangeFiniteProjectiveReflexive
import Definitions.hex_90.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCycPerfd
import Definitions.hex_9b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankDualAndRangeDualMapBaseChange
import Definitions.hex_f2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyRChainOfIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct
open scoped Pointwise ChangeOfRings
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB GlobalTheory.ChainPts.SysB.RingEx
open GlobalTheory.PDivGroup GlobalTheory.RingChain GlobalTheory.PerfdLat GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published

theorem GlobalTheory.ChainPts.SysB.RingEx.omegaBCMap_bijective {p : ℕ} [Fact p.Prime] {R : Type} (R' : Type)
    [CommRing R] [CommRing R'] [Algebra R R'] [IsAdicComplete (Ideal.span {(p : R')}) R']
    (G : GlobalTheory.PDivGroup p R) {M : Type} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] (c : M →ₗ[R] G.omega) (hc : IsLevels c) :
    Function.Bijective (G.omegaBCMap (R' := R') c) := by sorry
