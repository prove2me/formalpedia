-- Prove2me | Theorems.hex_c4.hex_b5.Thm_GlobalTheory_SkewCentral_exists_sym_idem
-- name    : GlobalTheory.SkewCentral.exists_sym_idem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:06:08.559327+00:00
-- url     : https://prove2.me/theorems/c4b55527-499f-59de-a1ec-4cf1b2ff3946
-- title:
--   Skew Central: exists sym idem
-- statement:
--   The Skew Central construction uses the exists sym idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSkewLatticeMoverWithDeterminant.lean#L37-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSkewLatticeMoverWithDeterminant.lean#L37-L64

import Mathlib
import Definitions.hex_2a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLocalComponentUnitaryMatrix
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryHeckeCharacterValues
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecEq
import Definitions.hex_c0.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaximalAboveOfDvdNormHost
import Definitions.hex_3c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSkewLatticeMoverWithDeterminant
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum GlobalTheory.FunObj.StdDatum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
open scoped nonZeroDivisors
open GlobalTheory.NormSum
noncomputable section
open GlobalTheory GlobalTheory.SkewCentral

theorem GlobalTheory.SkewCentral.exists_sym_idem (D : D7) (m : ℕ) (hm : 0 < m) : ∃ e ∈ OhE D, e * e = e ∧ sgA D e = e ∧
    (∀ n : ℕ, 0 < n → Nat.Coprime n m → ∃ w ∈ OhE D, e = (n : AE D) * w) ∧
    (∀ k : ℕ, ∃ w ∈ OhE D, 1 - e = (m : AE D) ^ k * w) := by sorry
