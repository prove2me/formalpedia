-- Prove2me | Theorems.hex_60.hex_ef.Thm_GlobalTheory_ConjParahoric_inv_blocks
-- name    : GlobalTheory.ConjParahoric.inv_blocks
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:13:46.406142+00:00
-- url     : https://prove2.me/theorems/60efd861-b095-5cea-b1b4-1b9916fc02e6
-- title:
--   Conj Parahoric: inv blocks
-- statement:
--   The Conj Parahoric construction uses the inv blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsParahoricTypeVectorAtConjugatePlace.lean#L22-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsParahoricTypeVectorAtConjugatePlace.lean#L22-L54

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_67.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsParahoricTypeVectorAtConjugatePlace
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.ConjParahoric
open Filter Topology
open ValuativeRel Matrix GlobalTheory.SplitWeil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.ConjParahoric.inv_blocks {r t : ℕ} (h : GL (Fin (r + t)) k) (hK : h ∈ KO k (Fin (r + t)))
    (hlow : ∀ (i : Fin t) (j : Fin r), valuation k (h.val (Fin.natAdd r i) (Fin.castAdd t j)) < 1) :
    (∀ (i : Fin t) (j : Fin r), valuation k ((h⁻¹).val (Fin.natAdd r i) (Fin.castAdd t j)) < 1) ∧
    valuation k ((h.val.submatrix (Fin.natAdd r) (Fin.natAdd r)).det *
      ((h⁻¹).val.submatrix (Fin.natAdd r) (Fin.natAdd r)).det - 1) < 1 := by sorry
