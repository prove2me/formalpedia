-- Prove2me | Theorems.hex_c2.hex_9c.Thm_GlobalTheory_SpanRing_exists_mem_span_corner_separable
-- name    : GlobalTheory.SpanRing.exists_mem_span_corner_separable
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:04:33.205965+00:00
-- url     : https://prove2.me/theorems/c29c58f8-d687-5edc-abfb-eac3eddc3f0e
-- title:
--   Span Ring: exists mem span corner separable
-- statement:
--   The Span Ring construction uses the exists mem span corner separable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMemSpanCornerSeparable.lean#L11-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMemSpanCornerSeparable.lean#L11-L48

import Mathlib
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanRingCornerIdealModuleIff
import Definitions.hex_f6.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanRepresentationDensityOfIsInternalConstituentStatement
import Definitions.hex_42.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCornerSeparableCharpolyOfIsInternalStatement
import Definitions.hex_07.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMemSpanCornerSeparable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices GlobalTheory.SpanRing
open GlobalTheory GlobalTheory.SpanRing

theorem GlobalTheory.SpanRing.exists_mem_span_corner_separable {K Γ : Type} [Field K] [Infinite K] [Group Γ] {n t : ℕ}
    (σ : Γ →* Matrix (Fin n) (Fin n) K) (a : Matrix (Fin n) (Fin t) K)
    (b : Matrix (Fin t) (Fin n) K) (h : AbsIrrDistinct (matRep σ)) (hba : b * a = 1)
    (hab : a * b ∈ Submodule.span K (Set.range σ)) :
    ∃ m ∈ Submodule.span K (Set.range σ), (b * m * a).charpoly.Separable := by sorry
