-- Prove2me | Theorems.hex_7e.hex_96.Thm_GlobalTheory_HerbLen_lengthIdentities_of_relLen
-- name    : GlobalTheory.HerbLen.lengthIdentities_of_relLen
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:07:42.000886+00:00
-- url     : https://prove2.me/theorems/7e965590-040e-593b-906d-9237d4ac4c28
-- title:
--   Herb Len: length Identities of rel Len
-- statement:
--   The Herb Len construction uses the length Identities of rel Len property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HerbrandLengthIdentitiesOfRelativeLength.lean#L298-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HerbrandLengthIdentitiesOfRelativeLength.lean#L298-L300

import Mathlib
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Definitions.hex_74.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreEig
import Definitions.hex_9e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticeRelativeLengthMapIffStatement
import Definitions.hex_5e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelLenChainAddStatement
import Definitions.hex_22.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeRelativeLengthOfSmulLeStatement
import Definitions.hex_05.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeRelativeLengthSmulEqRankMulValuationStatement
import Definitions.hex_c6.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankAddValuationIntegerSubmoduleEqFinrankSpanStatement
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinRootProdLinearFactorsStructureStatement
import Definitions.hex_4b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinRootProdLinearFactorsLatticeFactsStatement
import Definitions.hex_84.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEigenFiltrationPiecesAddValIntStatement
import Definitions.hex_db.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HerbrandLengthIdentitiesOfRelativeLength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity GlobalTheory.HermitianPreEigenvalues Polynomial Module
noncomputable section
open GlobalTheory GlobalTheory.HerbLen

theorem GlobalTheory.HerbLen.lengthIdentities_of_relLen : ∀ (C : Type) [Field C] (v : AddValuation C (WithTop ℝ)) (S : Type) [Fintype S] [DecidableEq S] (a : S → Int0 v), Function.Injective a → ∀ (N : ℕ) (Fil : Submodule (RS a) (Fin N → RS a)), (∀ (c : Int0 v) (x : Fin N → RS a), c ≠ 0 → c • x ∈ Fil → x ∈ Fil) → ∀ τ : S, ∀ r : ℝ, (r : WithTop ℝ) = yExp v a Fil τ → RelLen v ((eigSub a τ (Fin N → RS a)).map (comp a N τ)) ((preEig a Fil τ).map (comp a N τ)) r → LengthIdentities v a Fil τ := by sorry
