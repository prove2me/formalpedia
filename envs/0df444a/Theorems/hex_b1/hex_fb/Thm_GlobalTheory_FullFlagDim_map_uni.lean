-- Prove2me | Theorems.hex_b1.hex_fb.Thm_GlobalTheory_FullFlagDim_map_uni
-- name    : GlobalTheory.FullFlagDim.map_uni
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:47:18.571724+00:00
-- url     : https://prove2.me/theorems/b1fb3a9e-f6a5-5da8-897e-ee3c25ce5f90
-- title:
--   Full Flag Dim: map uni
-- statement:
--   The Full Flag Dim construction uses the map uni property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartResidueTrdegGeneric.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartResidueTrdegGeneric.lean#L27-L30

import Mathlib
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_28.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpMapResMap
import Definitions.hex_15.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AtlasLocalRingPoints
import Definitions.hex_07.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetUniEqOne
import Definitions.hex_f5.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowEquivSigma
import Definitions.hex_68.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsValuationIndependentMaximalStatement
import Definitions.hex_64.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartTrdegValuationBoundStatement
import Definitions.hex_54.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameConjugateFieldsAgreeStatement
import Definitions.hex_b7.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicallyIndependentLeTrdegStatement
import Definitions.hex_8a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartResidueTrdegGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.FlagGen
open GlobalTheory GlobalTheory.FullFlagDim

theorem GlobalTheory.FullFlagDim.map_uni {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ} (s : Low m → R) (j i : Fin m) :
    φ (uni s j i) = uni (fun q => φ (s q)) j i := by sorry
