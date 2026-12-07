-- Prove2me | Theorems.hex_55.hex_d3.Thm_GlobalTheory_SoStable_so_stable
-- name    : GlobalTheory.SoStable.so_stable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:42:43.902194+00:00
-- url     : https://prove2.me/theorems/55d3bdb8-4c78-53ec-ad43-7f22b4064a65
-- title:
--   So Stable: so stable
-- statement:
--   The So Stable construction uses the so stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepresentationPreservesSpace.lean#L13-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepresentationPreservesSpace.lean#L13-L41

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_6e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicPlaceDecompositionStatement
import Definitions.hex_fc.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryActionSchwartzInfStatement
import Definitions.hex_9b.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearBarLocalThetaFactorStatement
import Definitions.hex_69.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTrivialAtPlaceProductStatement
import Definitions.hex_ad.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open GlobalTheory GlobalTheory.SoStable

theorem GlobalTheory.SoStable.so_stable : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' → ∀ γ, ∀ Φ' ∈ G.M'.So B.ψ B.τ₁, om' γ Φ' ∈ G.M'.So B.ψ B.τ₁ := by sorry
