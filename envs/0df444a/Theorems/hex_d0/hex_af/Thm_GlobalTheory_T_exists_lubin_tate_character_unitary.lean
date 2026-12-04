-- Prove2me | Theorems.hex_d0.hex_af.Thm_GlobalTheory_T_exists_lubin_tate_character_unitary
-- name    : GlobalTheory.T.exists_lubin_tate_character_unitary
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:40:43.684848+00:00
-- url     : https://prove2.me/theorems/d0af7d5b-1a20-5d6a-9e51-cabbe4a0ada4
-- title:
--   T: exists lubin tate character unitary
-- statement:
--   The T construction uses the exists lubin tate character unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsLubinTateCharacterUnitaryStatement.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsLubinTateCharacterUnitaryStatement.lean#L13-L15

import Mathlib
import Definitions.hex_92.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLubinTateCharacterUnitary
import Mathlib
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Definitions.hex_2a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasPeriods
import Definitions.hex_ec.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLubinTateCharacterUnitaryStatement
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
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_lubin_tate_character_unitary : ∀ {l : ℕ} [Fact l.Prime] (K : FinExt l), ∃ χ : ↥(GK K) →* (↥K.1)ˣ, IsLTChar K χ ∧
    Continuous (fun g => (((χ g : (↥K.1)ˣ) : ↥K.1) : Om l)) ∧ ∀ g, ‖(((χ g : (↥K.1)ˣ) : ↥K.1) : Om l)‖ = 1 := by sorry
