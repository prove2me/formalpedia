-- Prove2me | Theorems.hex_52.hex_6f.Thm_GlobalTheory_Mem_Col2_AdT_Opn_val_inv_le
-- name    : GlobalTheory.Mem.Col2.AdT.Opn.val_inv_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T21:42:42.144215+00:00
-- url     : https://prove2.me/theorems/526f08e4-8a7e-5818-861d-065e72e0e7fa
-- title:
--   Opn: val inv le
-- statement:
--   The Opn construction uses the val inv le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepLevelContainsDeepCongruenceAtBadPrime.lean#L48-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepLevelContainsDeepCongruenceAtBadPrime.lean#L48-L70

import Mathlib
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_e1.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralAtOfComponentZeroUnderPrime
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Definitions.hex_eb.hex_f0.Def_Formalism_LocalToGlobal_Columns_RecLevelLocP
import Definitions.hex_3a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepLevelContainsDeepCongruenceAtBadPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.AdT GlobalTheory.Mem.Col2.AdT.Opn
open scoped TensorProduct
open Filter Topology

theorem GlobalTheory.Mem.Col2.AdT.Opn.val_inv_le {K Γ : Type} [CommRing K] [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ) {n : ℕ}
    (X Y : Matrix (Fin n) (Fin n) K) (h : (1 + X) * (1 + Y) = 1) (ε : Γ) (hε : ε < 1) (hY : ∀ a b, w (Y a b) ≤ ε) (a b : Fin n) :
    w (X a b) ≤ ε := by sorry
