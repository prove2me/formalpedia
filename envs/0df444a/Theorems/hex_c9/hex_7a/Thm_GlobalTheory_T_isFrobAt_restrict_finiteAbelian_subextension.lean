-- Prove2me | Theorems.hex_c9.hex_7a.Thm_GlobalTheory_T_isFrobAt_restrict_finiteAbelian_subextension
-- name    : GlobalTheory.T.isFrobAt_restrict_finiteAbelian_subextension
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:40:38.4439+00:00
-- url     : https://prove2.me/theorems/c97aebb2-4ac5-58f1-abc8-1006f3ec22db
-- title:
--   T: is Frob At restrict finite Abelian subextension
-- statement:
--   The T construction uses the is Frob At restrict finite Abelian subextension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFrobAtRestrictFiniteAbelianSubextensionStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFrobAtRestrictFiniteAbelianSubextensionStatement.lean#L8-L9

import Mathlib
import Definitions.hex_51.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFrobAtRestrictFiniteAbelianSubextension
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
import Definitions.hex_44.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFrobAtRestrictFiniteAbelianSubextensionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal Neutral.B1
open scoped nonZeroDivisors
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isFrobAt_restrict_finiteAbelian_subextension : ∀ {K : Type} [Field K] [NumberField K] {Ω : Type} [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (e : Ω ≃ₐ[K] AlgebraicClosure K) (L : IntermediateField K (AlgebraicClosure K)) (h : IsFiniteAbelian K L) (v : HeightOneSpectrum (𝓞 K)) (A : ValuationSubring Ω), Formalism.ConjugateSelfDual.IsPlaceOver A v → ∀ σ : Formalism.ConjugateSelfDual.G K Ω, Formalism.ConjugateSelfDual.IsFrob (F := K) A (Formalism.ConjugateSelfDual.normV v) σ → ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.LiesOver v.asIdeal → haveI := h.finiteDimensional; haveI := h.isGalois; IsFrobAt K L (AlgEquiv.restrictNormalHom L ((e.symm.trans σ).trans e)) Q := by sorry
