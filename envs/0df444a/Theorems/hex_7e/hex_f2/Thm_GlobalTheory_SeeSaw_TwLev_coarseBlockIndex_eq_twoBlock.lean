-- Prove2me | Theorems.hex_7e.hex_f2.Thm_GlobalTheory_SeeSaw_TwLev_coarseBlockIndex_eq_twoBlock
-- name    : GlobalTheory.SeeSaw.TwLev.coarseBlockIndex_eq_twoBlock
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:43:56.679084+00:00
-- url     : https://prove2.me/theorems/7ef2724a-c5e3-5676-95ae-6d1f51a9e233
-- title:
--   Tw Lev: coarse Block Index eq two Block
-- statement:
--   The Tw Lev construction uses the coarse Block Index eq two Block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwistedTupleReadingLevelCharacter.lean#L107-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwistedTupleReadingLevelCharacter.lean#L107-L114

import Mathlib
import Definitions.hex_f7.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RdLevOn
import Definitions.hex_48.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RepresentativeImagePointOfLift
import Definitions.hex_39.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsPtOfOfRat
import Definitions.hex_03.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedTupleReadingLevelCharacter
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f8.hex_7d.Thm_PI_QnHermHaar_starE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.UG GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TypeLev Matrix Formalism.L2.Forms GlobalTheory.SeeSaw.TwLev
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.TwLev
variable {κ : Type} [CommRing κ] {n r b : ℕ}

theorem GlobalTheory.SeeSaw.TwLev.coarseBlockIndex_eq_twoBlock (hn : n = r + b) : (fun i : Fin n => coarse r [b] i.val) = Formalism.L2.DIV.blk2 r := by sorry
