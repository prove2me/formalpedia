-- Prove2me | Theorems.hex_75.hex_06.Thm_P2M_GlobalTheory_ParahoricSph_emb__mem_KO_c2a5f3446373
-- name    : P2M_GlobalTheory_ParahoricSph_emb__mem_KO_c2a5f3446373
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:13:09.53075+00:00
-- url     : https://prove2.me/theorems/750657e6-2032-5338-a2d2-6ee869615280
-- title:
--   P2 M Global Theory Parahoric Sph emb  mem KO c2a5f3446373: P2 M Global Theory Parahoric Sph emb  mem KO c2a5f3446373
-- statement:
--   The P2 M Global Theory Parahoric Sph emb  mem KO c2a5f3446373 construction uses the P2 M Global Theory Parahoric Sph emb  mem KO c2a5f3446373 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SphericalFactorsOfParahoricVectorTwoBlockProduct.lean#L81-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SphericalFactorsOfParahoricVectorTwoBlockProduct.lean#L81-L94

import Mathlib
import Definitions.hex_9b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIwVecTrivial
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_bb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalFactorsOfParahoricVectorTwoBlockProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.ThetaGL GlobalTheory.TameIwahori ValuativeRel
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ParahoricSph
open Matrix
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_ParahoricSph_emb__mem_KO_c2a5f3446373 {r t : ℕ} {m₁ : GL (Fin r) k} {m₂ : GL (Fin t) k} (h₁ : m₁ ∈ KO k (Fin r))
    (h₂ : m₂ ∈ KO k (Fin t)) :
    emb₂ k (stdSum (rfl : r + t = r + t)) (m₁, m₂) ∈ KO k (Fin (r + t)) := by sorry

alias «GlobalTheory».«ParahoricSph».«emb₂_mem_KO» := P2M_GlobalTheory_ParahoricSph_emb__mem_KO_c2a5f3446373
