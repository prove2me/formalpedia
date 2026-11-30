-- Prove2me | Theorems.hex_b8.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocFibreFinite_blowUpFrac_X_none_04ef3c335a5c
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocFibreFinite_blowUpFrac_X_none_04ef3c335a5c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:38:32.567102+00:00
-- url     : https://prove2.me/theorems/b85eb3cd-a822-4bba-9238-3bd24d80bde3
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Blow Up Over Loc Fibre Finite blow Up Frac X none 04ef3c335a5c: P2 M Ground Theory Heights  Heights Numbers DVR Blow Up Over Loc Fibre Finite blow Up Fr
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Blow Up Over Loc Fibre Finite blow Up Frac X none 04ef3c335a5c construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Blow Up Over Loc Fibre Finite blow Up Frac X none 04ef3c335a5c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpOverLocFibreFinite.lean#L43-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpOverLocFibreFinite.lean#L43-L50

import Mathlib
import Definitions.hex_2e.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOverLocFamilyFiniteCut
import Definitions.hex_ac.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpLocRingIso
import Definitions.hex_9b.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpLocalChart
import Definitions.hex_ab.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_LiftFormNotMemBlowUpOf
import Definitions.hex_50.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocInChart
import Definitions.hex_52.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingIsLocal
import Definitions.hex_88.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingNoetherian
import Definitions.hex_49.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingDimLe
import Definitions.hex_f2.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMinimalPrimeMultiHomog
import Definitions.hex_96.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSupSpanMultiHomog
import Definitions.hex_33.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyDimensionInequality
import Definitions.hex_31.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocFibreFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
universe u
open GroundTheory.Heights₂.Heights.NumbersDVR.BlowUpOverLocFibreFinite
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} {J : Type} {R : Type u} [CommRing R]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocFibreFinite_blowUpFrac_X_none_04ef3c335a5c (P : Ideal (MRing ι R)) (u : J → MRing ι R) (j : J) :
    blowUpFrac P u (X ⟨none, j⟩) =
      algebraMap (MRing ι R ⧸ P) (FractionRing (MRing ι R ⧸ P)) (Ideal.Quotient.mk P (u j)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«BlowUpOverLocFibreFinite».«blowUpFrac_X_none» := P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocFibreFinite_blowUpFrac_X_none_04ef3c335a5c
