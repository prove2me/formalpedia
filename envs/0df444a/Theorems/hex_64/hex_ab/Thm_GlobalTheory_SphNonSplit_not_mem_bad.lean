-- Prove2me | Theorems.hex_64.hex_ab.Thm_GlobalTheory_SphNonSplit_not_mem_bad
-- name    : GlobalTheory.SphNonSplit.not_mem_bad
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:04:00.050005+00:00
-- url     : https://prove2.me/theorems/64ab052e-8024-5376-ab7e-1308762f448e
-- title:
--   Sph Non Split: not mem bad
-- statement:
--   The Sph Non Split construction uses the not mem bad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GaloisFamilyPolarized.lean#L41-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GaloisFamilyPolarized.lean#L41-L66

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_f9.hex_81.Def_Formalism_LocalToGlobal_GaloisLevelStructure_LevelQ
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_71.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlMemPlacesOver
import Definitions.hex_12.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfNotIsConjPl
import Definitions.hex_6c.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfIsConjPl
import Definitions.hex_52.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_AgreementAtAlmostAllSplitPrimes
import Definitions.hex_ea.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FixedVectorOfMemIsotypicComponentStatement
import Definitions.hex_8a.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaloisFamilyPolarized
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.SphNonSplit

theorem GlobalTheory.SphNonSplit.not_mem_bad (D : D7) (cf : CharFrame D) (C : NChoice D) (tp : TupTied D cf C)
    (hsp : ∀ v, v ∈ placesOver D.host.E D.host.pde ∨ v ∈ placesOver D.host.E D.host.pde' → IsSplitPl D.host v)
    (w0 : D.what₂.places.Pl) (j : Fin D.R.m) (w : PlE D.host) (v : HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E)))
    (hw : NG.OverPl w v) (hs : ¬ IsSplitPl D.host w) :
    v ∉ gPl D ∪ qPl D (tp.tup (D.what₂.muTw w0) j) := by sorry
