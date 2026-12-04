-- Prove2me | Theorems.hex_84.hex_7e.Thm_GlobalTheory_CompanionTheory_EmbBridge_isInducing
-- name    : GlobalTheory.CompanionTheory.EmbBridge.isInducing
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:04:41.123665+00:00
-- url     : https://prove2.me/theorems/847e177f-e129-479d-beca-5a79614692f1
-- title:
--   Emb Bridge: is Inducing
-- statement:
--   The Emb Bridge construction uses the is Inducing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalGaloisEmbeddingExtension.lean#L68-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalGaloisEmbeddingExtension.lean#L68-L87

import Mathlib
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Definitions.hex_2a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasPeriods
import Definitions.hex_83.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniqueEmbeddingExtension
import Definitions.hex_6d.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGaloisEmbeddingExtension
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
open scoped Classical Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EmbBridge
variable {E : Type} [Field E] [NumberField E] {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.EmbBridge.isInducing (w : HeightOneSpectrum (𝓞 E)) (φ : w.adicCompletion E →+* Om l) (hφ : Continuous φ) :
    Topology.IsInducing φ := by sorry
