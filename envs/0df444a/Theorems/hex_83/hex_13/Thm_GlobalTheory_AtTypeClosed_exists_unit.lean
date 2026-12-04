-- Prove2me | Theorems.hex_83.hex_13.Thm_GlobalTheory_AtTypeClosed_exists_unit
-- name    : GlobalTheory.AtTypeClosed.exists_unit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:54:43.718381+00:00
-- url     : https://prove2.me/theorems/83139761-7259-56d6-9dcd-bbe764f3218d
-- title:
--   At Type Closed: exists unit
-- statement:
--   The At Type Closed construction uses the exists unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RanksFourToFrame.lean#L38-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RanksFourToFrame.lean#L38-L49

import Mathlib
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_0a.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAtTypeAndOrd
import Definitions.hex_70.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RanksFourToFrame
import Theorems.hex_4b.hex_58.Thm_Formalism_HC_D7_exists_unit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.AtTypeClosed
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
variable {X : Fields} {Pr : Primes X}

theorem GlobalTheory.AtTypeClosed.exists_unit (hPr : Pr.Ok) {i : Fin 2} {w : HeightOneSpectrum (𝓞 X.E)} (hw : w ∈ Pr.vG i) (a : (ZMod (Pr.g i))ˣ) :
    ∃ x : (𝓞 X.E ⧸ w.asIdeal)ˣ, (x : 𝓞 X.E ⧸ w.asIdeal) = (((a : ZMod (Pr.g i)).val : ℕ) : 𝓞 X.E ⧸ w.asIdeal) := by sorry
