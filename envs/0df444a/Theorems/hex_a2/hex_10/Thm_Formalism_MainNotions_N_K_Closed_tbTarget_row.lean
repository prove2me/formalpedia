-- Prove2me | Theorems.hex_a2.hex_10.Thm_Formalism_MainNotions_N_K_Closed_tbTarget_row
-- name    : Formalism.MainNotions.N.K.Closed.tbTarget_row
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T19:15:29.620335+00:00
-- url     : https://prove2.me/theorems/a21052cc-5b7a-57d7-9a72-109e4910c50f
-- title:
--   Closed: tb Target row
-- statement:
--   The Closed construction uses the tb Target row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/StatementOneBFromUnramified.lean#L45-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/StatementOneBFromUnramified.lean#L45-L52

import Definitions.hex_14.hex_7f.Def_Formalism_AdmissibleDesigns_StatementOneBChangedOfOpen
import Definitions.hex_41.hex_4f.Def_Formalism_AdmissibleDesigns_HRhoFull
import Definitions.hex_c5.hex_03.Def_Formalism_AdmissibleDesigns_FirstCharacterIndexNeZero
import Definitions.hex_8b.hex_f4.Def_Formalism_AdmissibleDesigns_PhiWRhoT
import Definitions.hex_26.hex_53.Def_Formalism_AdmissibleDesigns_RowTieInOf
import Definitions.hex_ae.hex_d2.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseLin
import Definitions.hex_24.hex_56.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BlochKatoAnnihilatorAboveL
import Definitions.hex_e5.hex_93.Def_Development_AutomorphicArithmetic_ResidueCharacters_LenLeTorsion
import Definitions.hex_ae.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachHypothesisCrystallineLattices
import Definitions.hex_d8.hex_1c.Def_Formalism_AdmissibleDesigns_AdmG5OfAdm51AdmG5
import Definitions.hex_9a.hex_df.Def_Formalism_SharpRestriction_LevelLetterCocycles_QpowOfTw
import Definitions.hex_5c.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_WildPro
import Definitions.hex_12.hex_27.Def_Formalism_AdmissibleDesigns_StatementOneBFromUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core] [hH0Fin : Fact Formalism.MainNotions.N.K.H0.FinCore]
noncomputable section
open Finset Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Closed
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Formalism.RepresentationBoundsCohomology.JL Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.JS Formalism.RepresentationBoundsCohomology.SplitClassesAll Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology Formalism.RepresentationBoundsCohomology.FIN
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop cupFG)
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData RingDef)
open Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.RepresentationBoundsCohomology.SF Formalism.MainNotions.N.K.St
attribute [local instance 2000] Topo.fracTopology Topo.rTopology
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
  (dc : TruncatedSeriesCountingIdentities.Decl D i) (g0 : GE D.nd) (eB e₁ s : D.nd.X i → MatN D.nd i)
  (Dd : RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))
  [∀ k, SMulCommClass Dd.R' (D.nd.O i) (blockRestrictedRepresentationType (RepresentationBoundsCohomology.blk D.R) Dd.ρk k)]
  [∀ k, IsScalarTower Dd.T' Dd.R' (blockRestrictedRepresentationType (RepresentationBoundsCohomology.blk D.R) Dd.ρk k)]
  (hD : RingDef (D.nd.O i) (D.nd.T i) (RepresentationBoundsCohomology.repX D.nd r) π (chiU D.nd i 1) (epsU D.nd i) g0 eB e₁ s Dd)
  (hc : TruncatedSeriesCountingIdentities.FamilyContinuous (D := D) i r) (cB : ℕ)
include hD hc
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

theorem Formalism.MainNotions.N.K.Closed.tbTarget_row (hN : RepresentationBoundsCohomology.NormAt D.nd r ρ π) (hTB : EmbeddingTypes.admTB i r π dc cB) (hG : K.SelfGood i)
    (hTie : TruncatedSeriesCountingIdentities.LocalCoefficientCompatibility i) (hF : TruncatedSeriesCountingIdentities.FontaineAtPlacesOverL i) (hG2 : TruncatedSeriesCountingIdentities.admG2 i r ρ π) (hdec : TruncatedSeriesCountingIdentities.SemisimpleDecomposition i r ρ π) :
    TB.TBTarget i dc Dd cB := by sorry
