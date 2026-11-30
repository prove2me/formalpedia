-- Prove2me | Theorems.hex_70.hex_6e.Thm_GlobalTheory_OverCompare_mem_stabFun_iff_part
-- name    : GlobalTheory.OverCompare.mem_stabFun_iff_part
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T10:47:14.886195+00:00
-- url     : https://prove2.me/theorems/706ed8dc-34a7-44de-9d62-ad728c2454ab
-- title:
--   Over Compare: mem stab Fun iff part
-- statement:
--   The Over Compare construction uses the mem stab Fun iff part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValuedAlgebraMapLtOneIff.lean#L576-L603
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValuedAlgebraMapLtOneIff.lean#L576-L603

import Mathlib
import Definitions.hex_6b.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SplittingProjection
import Definitions.hex_04.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_OverPlaceIntegralForm
import Definitions.hex_d2.hex_86.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGlobalUniformizerResidueRepresentatives
import Definitions.hex_39.hex_3d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SplitUnitaryGroupIso
import Definitions.hex_ef.hex_96.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Transport
import Definitions.hex_8e.hex_04.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabstd
import Definitions.hex_93.hex_80.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuedAlgebraMapLtOneIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OverCompare
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct

theorem GlobalTheory.OverCompare.mem_stabFun_iff_part {n A S K O : Type} [Fintype n] [DecidableEq n] [CommRing A] [CommRing S]
    [Algebra S A] [CommRing K] [CommRing O] [Algebra O K] (p : A →+* K)
    (Λ : Submodule S (n → A)) (Λ' : Submodule O (n → K))
    (hΛ : ∀ y, y ∈ Λ' ↔ ∃ x ∈ Λ, (fun i => p (x i)) = y)
    {M M' : Type} [AddCommGroup M] [Module S M] [AddCommGroup M']
    [Module O M'] (f₀ : Λ →ₗ[S] M) (f : Λ' →ₗ[O] M') (ε : M ≃+ M')
    (hf : ∀ (x : Λ) (y : Λ'), (∀ i, y.1 i = p (x.1 i)) → f y = ε (f₀ x))
    (g : GL n A) (hg : g ∈ stabGL Λ) (hg' : bc p g ∈ stabGL Λ') :
    g ∈ stabFun Λ f₀ ↔ bc p g ∈ stabFun Λ' f := by sorry
