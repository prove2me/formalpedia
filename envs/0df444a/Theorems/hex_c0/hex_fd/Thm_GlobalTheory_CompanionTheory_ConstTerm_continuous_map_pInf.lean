-- Prove2me | Theorems.hex_c0.hex_fd.Thm_GlobalTheory_CompanionTheory_ConstTerm_continuous_map_pInf
-- name    : GlobalTheory.CompanionTheory.ConstTerm.continuous_map_pInf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:10:55.131132+00:00
-- url     : https://prove2.me/theorems/c0fda723-4763-5638-9eba-bbc2008efd41
-- title:
--   Const Term: continuous map p Inf
-- statement:
--   The Const Term construction uses the continuous map p Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableOnFundamentalDomain.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableOnFundamentalDomain.lean#L26-L28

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

theorem GlobalTheory.CompanionTheory.ConstTerm.continuous_map_pInf :
    Continuous (GeneralLinearGroup.map (n := Fin a) (pInf E)) := by sorry
