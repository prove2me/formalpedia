-- Prove2me | Theorems.hex_6b.hex_55.Thm_GlobalTheory_Mem_Col2_Reside_stabFun_congr
-- name    : GlobalTheory.Mem.Col2.Reside.stabFun_congr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T11:17:03.32001+00:00
-- url     : https://prove2.me/theorems/6b552fdc-a02f-5615-98f2-3a9e2ed94cf6
-- title:
--   Reside: stab Fun congr
-- statement:
--   The Reside construction uses the stab Fun congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InclMulInvMul.lean#L54-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InclMulInvMul.lean#L54-L60

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_77.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FunKilled
import Definitions.hex_11.hex_47.Def_Formalism_LocalToGlobal_Columns_RecLevelStep
import Definitions.hex_95.hex_93.Def_Formalism_LocalToGlobal_Columns_LevPackFrLat
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InclMulInvMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.Reside

theorem GlobalTheory.Mem.Col2.Reside.stabFun_congr {m A R M M' : Type} [Fintype m] [DecidableEq m] [CommRing A] [CommRing R] [Algebra R A]
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] (Λ : Submodule R (m → A)) (f : Λ →ₗ[R] M) (f' : Λ →ₗ[R] M')
    (hk : ∀ x, f x = 0 → f' x = 0) {g : GL m A} (hg : g ∈ stabFun Λ f) : g ∈ stabFun Λ f' := by sorry
