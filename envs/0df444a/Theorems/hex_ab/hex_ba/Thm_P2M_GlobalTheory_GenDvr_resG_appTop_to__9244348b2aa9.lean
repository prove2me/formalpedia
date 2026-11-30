-- Prove2me | Theorems.hex_ab.hex_ba.Thm_P2M_GlobalTheory_GenDvr_resG_appTop_to__9244348b2aa9
-- name    : P2M_GlobalTheory_GenDvr_resG_appTop_to__9244348b2aa9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:19:35.323785+00:00
-- url     : https://prove2.me/theorems/abbae49c-f467-56fb-bff1-ca7840f26a7e
-- title:
--   P2 M Global Theory Gen Dvr res G app Top to  9244348b2aa9: P2 M Global Theory Gen Dvr res G app Top to  9244348b2aa9
-- statement:
--   The P2 M Global Theory Gen Dvr res G app Top to  9244348b2aa9 construction uses the P2 M Global Theory Gen Dvr res G app Top to  9244348b2aa9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PolarisationSectionGeneratesOfSpecialFibre.lean#L82-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PolarisationSectionGeneratesOfSpecialFibre.lean#L82-L83

import Mathlib
import Definitions.hex_a4.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_FinLocalCutAt
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_3d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarisationSectionGeneratesOfSpecialFibre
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
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory GlobalTheory.GenDvr
open IsLocalRing ReciprocityTheory.ChartRestriction.G.H1

theorem P2M_GlobalTheory_GenDvr_resG_appTop_to__9244348b2aa9 {V : Type} [CommRing V] {X : Scheme.{0}} (p : X ⟶ Sp V) (U : X.Opens) (a : V) :
    resG X (le_top : U ≤ ⊤) (p.appTop.hom (toΓ V a)) = constFn p U a := by sorry

alias «GlobalTheory».«GenDvr».«resG_appTop_toΓ» := P2M_GlobalTheory_GenDvr_resG_appTop_to__9244348b2aa9
