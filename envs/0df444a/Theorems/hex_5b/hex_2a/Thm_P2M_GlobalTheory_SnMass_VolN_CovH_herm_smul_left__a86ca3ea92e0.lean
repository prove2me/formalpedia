-- Prove2me | Theorems.hex_5b.hex_2a.Thm_P2M_GlobalTheory_SnMass_VolN_CovH_herm_smul_left__a86ca3ea92e0
-- name    : P2M_GlobalTheory_SnMass_VolN_CovH_herm_smul_left__a86ca3ea92e0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:14:21.79249+00:00
-- url     : https://prove2.me/theorems/5b2a35e9-a6d0-53ca-9af0-ca3cbd6eb81b
-- title:
--   P2 M Global Theory Sn Mass Vol N Cov H herm smul left  a86ca3ea92e0: P2 M Global Theory Sn Mass Vol N Cov H herm smul left  a86ca3ea92e0
-- statement:
--   The P2 M Global Theory Sn Mass Vol N Cov H herm smul left  a86ca3ea92e0 construction uses the P2 M Global Theory Sn Mass Vol N Cov H herm smul left  a86ca3ea92e0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeMiddleLatticeHomLatticeIdeal.lean#L308-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeMiddleLatticeHomLatticeIdeal.lean#L308-L310

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_61.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingOfBall
import Definitions.hex_21.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualTupleIdealsCastAdd
import Definitions.hex_ce.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentMiddleRowMemHomLattice
import Definitions.hex_db.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeInverseDifferentPowMulLattice
import Definitions.hex_4c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeMiddleLatticeHomLatticeIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.VolN.CovH
open GlobalTheory.HomCovolume GlobalTheory.SnMass.FrameDual GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase

theorem P2M_GlobalTheory_SnMass_VolN_CovH_herm_smul_left__a86ca3ea92e0 {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (x y : Fin n → ℂ) :
    herm H (c • x) y = c * herm H x y := by sorry

alias «GlobalTheory».«SnMass».«VolN».«CovH».«herm_smul_left'» := P2M_GlobalTheory_SnMass_VolN_CovH_herm_smul_left__a86ca3ea92e0
