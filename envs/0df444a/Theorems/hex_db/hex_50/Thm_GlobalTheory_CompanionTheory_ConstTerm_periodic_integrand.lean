-- Prove2me | Theorems.hex_db.hex_50.Thm_GlobalTheory_CompanionTheory_ConstTerm_periodic_integrand
-- name    : GlobalTheory.CompanionTheory.ConstTerm.periodic_integrand
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:31:46.485973+00:00
-- url     : https://prove2.me/theorems/db503452-10c7-549f-b0bb-21a2128ee8e2
-- title:
--   Const Term: periodic integrand
-- statement:
--   The Const Term construction uses the periodic integrand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableOnFundamentalDomain.lean#L80-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableOnFundamentalDomain.lean#L80-L86

import Definitions.hex_67.hex_6f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_BlockMatrixIdentity_BlockMatOne
import Definitions.hex_f0.hex_70.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AdlEqZeroOfMemNbhd
import Definitions.hex_49.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOnFundamentalDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl PositivityTheory.Affgl.CT Topology Matrix
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConstTerm
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a r : ℕ}
omit [IsTotallyComplex E]

theorem GlobalTheory.CompanionTheory.ConstTerm.periodic_integrand (φ : GA E a → ℂ) (hl : ∀ (γ : GL (Fin a) E) (g : GA E a), φ (ratGL E a γ * g) = φ g)
    (g : GA E a) {n : BlockIx a r → Ad E} (hn : n ∈ ratN E a r) (x : BlockIx a r → Ad E) :
    φ (unip (n + x) * g) = φ (unip x * g) := by sorry
