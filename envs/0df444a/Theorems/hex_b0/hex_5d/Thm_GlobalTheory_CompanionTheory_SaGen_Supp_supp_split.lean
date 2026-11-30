-- Prove2me | Theorems.hex_b0.hex_5d.Thm_GlobalTheory_CompanionTheory_SaGen_Supp_supp_split
-- name    : GlobalTheory.CompanionTheory.SaGen.Supp.supp_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:17:17.808956+00:00
-- url     : https://prove2.me/theorems/b05d1f27-8588-53d3-920c-bd3c2bb20941
-- title:
--   Supp: supp split
-- statement:
--   The Supp construction uses the supp split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SpecialUnitarySupportProduct.lean#L96-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SpecialUnitarySupportProduct.lean#L96-L111

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_2c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxProduct
import Definitions.hex_4b.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpecialUnitarySupportProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.Supp
open GlobalTheory.CompanionTheory.Sa2Prod
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.SaGen.Supp.supp_split (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E) {a b : AF F}
    (ha : a * a = a) (hb : b * b = b) (hab : a * b = 0) {g : HA (AF F) σ J} (hg : g ∈ SUSupp σ J (a + b)) :
    ∃ x ∈ SUSupp σ J a, ∃ y ∈ SUSupp σ J b, g = x * y := by sorry
