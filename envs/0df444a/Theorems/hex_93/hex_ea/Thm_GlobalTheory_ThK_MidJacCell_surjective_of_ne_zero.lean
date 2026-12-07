-- Prove2me | Theorems.hex_93.hex_ea.Thm_GlobalTheory_ThK_MidJacCell_surjective_of_ne_zero
-- name    : GlobalTheory.ThK.MidJacCell.surjective_of_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:21:11.655547+00:00
-- url     : https://prove2.me/theorems/93eafa5c-3326-5333-abd6-9266dc4a308c
-- title:
--   Mid Jac Cell: surjective of ne zero
-- statement:
--   The Mid Jac Cell construction uses the surjective of ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetSubquotientCharExists.lean#L18-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetSubquotientCharExists.lean#L18-L33

import Mathlib
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDetProdConstAt
import Definitions.hex_7e.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeSignatureSum
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_6f.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubquotientTwistFiltration
import Definitions.hex_e5.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentationSigmaEquivReindexStatement
import Definitions.hex_a0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetSubquotientCharExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThK.DetProd
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.MidJacCell
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThK.MidJac
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.ThK.MidJacCell.surjective_of_ne_zero {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {σ : Representation ℂ G V} {ρ : Representation ℂ G W} (hρ : ρ.IsIrreducible) (F : σ.IntertwiningMap ρ)
    (hF : F ≠ 0) : Function.Surjective F := by sorry
