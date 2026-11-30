-- Prove2me | Theorems.hex_cd.hex_35.Thm_GlobalTheory_Amp_NfComp_mEmb_e
-- name    : GlobalTheory.Amp.NfComp.mEmb_e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:27:17.044423+00:00
-- url     : https://prove2.me/theorems/cd3510e7-0f15-5c1b-b062-b9ef22ed7c10
-- title:
--   Nf Comp: m Emb e
-- statement:
--   The Nf Comp construction uses the m Emb e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MovedDualVectorPairingBoundedMajorant.lean#L109-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MovedDualVectorPairingBoundedMajorant.lean#L109-L116

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_94.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormLeadingMinorMonomial
import Definitions.hex_d5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormDetInnerLeOfDetEqOne
import Definitions.hex_bf.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramSchmidtLengths
import Definitions.hex_2e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MajorantFlagLengthsInvarianceTorusPositivity
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_48.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MovedDualVectorPairingBoundedMajorant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.NfComp

theorem GlobalTheory.Amp.NfComp.mEmb_e (k r : ℕ) (m : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (a : Fin r) :
    mEmb k r m *ᵥ bvec (eI k r a) = bvec (eI k r a) := by sorry
