-- Prove2me | Theorems.hex_93.hex_8b.Thm_UpperTheory_Gal_CertificateRingHomMap_pClassFin_of
-- name    : UpperTheory.Gal.CertificateRingHomMap.pClassFin_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:36:57.329128+00:00
-- url     : https://prove2.me/theorems/938b520f-ca90-5349-b41c-1655a533947e
-- title:
--   Certificate Ring Hom Map: p Class Fin of
-- statement:
--   The Certificate Ring Hom Map construction uses the p Class Fin of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/PClassFin.lean#L32-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/PClassFin.lean#L32-L54

import Mathlib
import Definitions.hex_28.hex_a4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_CentralEig2
import Definitions.hex_18.hex_d1.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasure
import Definitions.hex_ca.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesFiniteClassDecomposition
import Definitions.hex_c5.hex_df.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_PClassFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefU GlobalTheory.PRep Formalism.L2.Host GlobalTheory.HeckeGal
open scoped Pointwise
open UpperTheory UpperTheory.Gal UpperTheory.Gal.CertificateRingHomMap

theorem UpperTheory.Gal.CertificateRingHomMap.pClassFin_of : ClassFin := by sorry
