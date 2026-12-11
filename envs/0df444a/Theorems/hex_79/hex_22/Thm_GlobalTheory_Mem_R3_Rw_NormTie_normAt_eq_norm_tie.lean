-- Prove2me | Theorems.hex_79.hex_22.Thm_GlobalTheory_Mem_R3_Rw_NormTie_normAt_eq_norm_tie
-- name    : GlobalTheory.Mem.R3.Rw.NormTie.normAt_eq_norm_tie
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T17:14:44.932255+00:00
-- url     : https://prove2.me/theorems/7922df7b-bc93-5352-85d4-945df3406011
-- title:
--   Norm Tie: norm At eq norm tie
-- statement:
--   The Norm Tie construction uses the norm At eq norm tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodRelationPreservesLevelFormLatticeNorm.lean#L27-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodRelationPreservesLevelFormLatticeNorm.lean#L27-L62

import Mathlib
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReadPk
import Definitions.hex_69.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameForm
import Definitions.hex_e9.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivFormsTie
import Definitions.hex_b8.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsUniqueIsCrd
import Definitions.hex_22.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodRelationPreservesLevelFormLatticeNorm
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Formalism.L2.DIV Formalism.L2.Rows
open scoped TensorProduct InnerProductSpace ComplexOrder
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.Mem.Col2.starE
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Rw.NormTie
set_option maxHeartbeats 2000000

theorem GlobalTheory.Mem.R3.Rw.NormTie.normAt_eq_norm_tie : ∀ (X : Stages) {px : PreX X.B.toPre} (I : ColIn X.B px) (hX : X.B.fields.Ok) (Xg : Finset (Gc X.B px → X.B.LL)) (tr : TrI X.B px) (a : I.ι) {O : Type} [CommRing O] {φ : O →+* ℂ} {s : Sp1 O φ (Gc X.B px)} (t : Tie1 X.toD7.what₂.embLL (mAU X I hX Xg tr true a) s) (e : Df.MtCx I a ≃ₗ[ℂ] s.A.T), (∀ y, IsCrd I hX a e (rowForm (D := X.toD7) (famR X I hX Set.univ Xg tr).A (lev1 I) (chr1 I) (tAll I a) y) (t.j y)) → ∀ x : (Df.MtHL I hX a).V, Formalism.HermitianLatticesTheory.normAt (Df.MtHL I hX a).b (Df.MtHL I hX a).X (InfinitePlace.mk X.B.embLL) x = ‖e (Df.toCx I hX a x)‖ := by sorry
