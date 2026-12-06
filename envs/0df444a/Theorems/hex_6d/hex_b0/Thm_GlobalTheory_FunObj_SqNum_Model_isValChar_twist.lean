-- Prove2me | Theorems.hex_6d.hex_b0.Thm_GlobalTheory_FunObj_SqNum_Model_isValChar_twist
-- name    : GlobalTheory.FunObj.SqNum.Model.isValChar_twist
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:31:17.4364+00:00
-- url     : https://prove2.me/theorems/6db0b539-0a02-5d12-9369-c9c7b8e2e529
-- title:
--   Model: is Val Char twist
-- statement:
--   The Model construction uses the is Val Char twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsValCharTwist.lean#L135-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsValCharTwist.lean#L135-L187

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterIdeleCharacterMatchUnique
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_48.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsValCharTwist
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.L2.Host (HChar embTau)
open GlobalTheory.ChiGrid
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.FunObj.SqNum.Model
variable (D : D7)
variable {D} {T : Type} {L : LevCh D T} {sc : Consts}

theorem GlobalTheory.FunObj.SqNum.Model.isValChar_twist {μ₀ : T} (hL : L.Is μ₀) (G : GridData L sc) (i j : Fin D.R.m) {s : ℕ} (hs : s ≤ halfRank D i j)
    {ξ : HChar D.host.E} (hf : ∃ n, 0 < n ∧ ξ.OrderDvd n) (htr : ξ.TrivOn D.host.F) (ht : ∀ P, ξ.TameAt P)
    (hu : ∀ P : HeightOneSpectrum (𝓞 D.host.E), P.under (𝓞 D.host.F) ∉ S1 D → ξ.UnrAt P) :
    GlobalTheory.CMVal.IsValChar (cmPhi D) s (kap D sc.cGap i j s) (condF G.pl) ∅ (nuH G μ₀ i j * ξ) := by sorry
