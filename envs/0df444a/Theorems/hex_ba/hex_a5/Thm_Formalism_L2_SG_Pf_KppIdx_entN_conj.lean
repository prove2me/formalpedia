-- Prove2me | Theorems.hex_ba.hex_a5.Thm_Formalism_L2_SG_Pf_KppIdx_entN_conj
-- name    : Formalism.L2.SG.Pf.KppIdx.entN_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:15:57.530553+00:00
-- url     : https://prove2.me/theorems/baa5a812-9c12-519d-bc25-0bac2e75f633
-- title:
--   Kpp Idx: ent N conj
-- statement:
--   The Kpp Idx construction uses the ent N conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppIdx.lean#L104-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppIdx.lean#L104-L109

import Mathlib
import Definitions.hex_a0.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKpp
import Definitions.hex_5b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppIdx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.KppIdx
open Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.Pf.AllRowsKpp
variable {s kk r : ℕ}
variable {g : ℕ}

theorem Formalism.L2.SG.Pf.KppIdx.entN_conj (ob : Bool) (N : Matrix (Fin r) (Fin r) (ZMod g)) (a b : ℕ) :
    entN (dM s kk ob * N * dM s kk ob) a b = dN s kk ob a * entN N a b * dN s kk ob b := by sorry
