-- Prove2me | Theorems.hex_b9.hex_88.Thm_GlobalTheory_CompanionTheory_DeRhamChar_exists_inv_fil
-- name    : GlobalTheory.CompanionTheory.DeRhamChar.exists_inv_fil
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:49:27.009902+00:00
-- url     : https://prove2.me/theorems/b9887e74-e4e5-5a8b-b169-0115d4c4f2e0
-- title:
--   De Rham Char: exists inv fil
-- statement:
--   The De Rham Char construction uses the exists inv fil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalCharacterInducedTiedSix.lean#L19-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalCharacterInducedTiedSix.lean#L19-L42

import Mathlib
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Definitions.hex_8c.hex_b8.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_LocTied6
import Definitions.hex_c3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitDetEmbMat
import Definitions.hex_75.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneNotMemFilOne
import Definitions.hex_34.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalCharacterInducedTiedSix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DeRhamChar
open Module GroundTheory.PAdicHodge
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.DeRhamChar.exists_inv_fil (a : ℤ) (x : Formalism.Per6.BdR l) (h1 : x ∈ Formalism.Per6.FilD l a) (h2 : x ∉ Formalism.Per6.FilD l (a + 1)) :
    ∃ y ∈ Formalism.Per6.FilD l (-a), x * y = 1 := by sorry
