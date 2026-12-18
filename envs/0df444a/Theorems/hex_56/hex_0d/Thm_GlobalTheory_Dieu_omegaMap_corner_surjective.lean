-- Prove2me | Theorems.hex_56.hex_0d.Thm_GlobalTheory_Dieu_omegaMap_corner_surjective
-- name    : GlobalTheory.Dieu.omegaMap_corner_surjective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T03:14:10.061055+00:00
-- url     : https://prove2.me/theorems/560dbcc9-dfa3-5647-a8f5-3def058938c8
-- title:
--   Dieu: omega Map corner surjective
-- statement:
--   The Dieu construction uses the omega Map corner surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIsoIsogenyOmegaAndDualSurjective.lean#L55-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIsoIsogenyOmegaAndDualSurjective.lean#L55-L67

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_f9.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppSurjectiveOfOmegaMapSurjectiveConnectedStatement
import Definitions.hex_4e.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleGroupIsogenyBasicPropertiesStatement
import Definitions.hex_85.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BialgHomSurjectiveIffFinrankKernelQuotientEqOneStatement
import Definitions.hex_5c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConnIsEtSplittingStatement
import Definitions.hex_21.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualIsConnOfIsEtPDivGroupStatement
import Definitions.hex_60.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomEqZeroOfIsConnOfIsEtStatement
import Definitions.hex_63.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoIsogenyOmegaAndDualSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Dieu
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

theorem GlobalTheory.Dieu.omegaMap_corner_surjective {G H G' H' : PDivGroup p k} (q : G ⟶ H)
    (hs : Function.Surjective (omegaMap G H q)) (i : G' ⟶ G) (π : G ⟶ G') (j : H' ⟶ H)
    (r : H ⟶ H') (hiπ : i ≫ π = 𝟙 G') (hq' : i ≫ q ≫ r ≫ j = i ≫ q) :
    Function.Surjective (omegaMap G' H' (i ≫ q ≫ r)) := by sorry
