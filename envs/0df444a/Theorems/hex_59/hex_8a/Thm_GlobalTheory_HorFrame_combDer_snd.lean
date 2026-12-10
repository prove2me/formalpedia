-- Prove2me | Theorems.hex_59.hex_8a.Thm_GlobalTheory_HorFrame_combDer_snd
-- name    : GlobalTheory.HorFrame.combDer_snd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T06:40:04.669744+00:00
-- url     : https://prove2.me/theorems/598ac625-2ab3-5692-b247-ea6eb1344150
-- title:
--   Hor Frame: comb Der snd
-- statement:
--   The Hor Frame construction uses the comb Der snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeDeRhamOnModificationOfFlagCover.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeDeRhamOnModificationOfFlagCover.lean#L49-L52

import Mathlib
import Definitions.hex_20.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKSIffKsRel
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_51.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvRFrMapOfIsReduced
import Definitions.hex_f3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeSpectrumDualNumberEq
import Definitions.hex_fe.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKodairaSpencerMatrixFirstOrderDeformationStatement
import Definitions.hex_3e.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineCoverWithDualNumberDerivationsStatement
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerTangentVectorsLiftStatement
import Definitions.hex_3c.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomDualNumberSndEqZeroStatement
import Definitions.hex_1a.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberDeformationExtendsAwayStatement
import Definitions.hex_45.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartFrameDeformationOfDerivationCombinatiStatement
import Definitions.hex_0c.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasicOpenKodairaSpencerLeftInverseStatement
import Definitions.hex_4d.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeDeRhamOnModificationOfFlagCover
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS GlobalTheory.TangentOrigin
open GlobalTheory.FlagMod GlobalTheory.TopForm
open GlobalTheory.FlagTan (dimFlag psiSet TIx HIx VIx IsTanFrame IsDef IsVert KSIso kap)
open GlobalTheory.AllWt (exOf)
open scoped Classical
open GlobalTheory GlobalTheory.HorFrame

theorem GlobalTheory.HorFrame.combDer_snd {R : Type} [CommRing R] {ι : Type} [Fintype ι] (δ : ι → (R →+* DualNumber R))
    (hδ : ∀ i s, (δ i s).fst = s) (A : ι → R) (s : R) :
    (combDer δ hδ A s).snd = ∑ i, A i * (δ i s).snd := by sorry
