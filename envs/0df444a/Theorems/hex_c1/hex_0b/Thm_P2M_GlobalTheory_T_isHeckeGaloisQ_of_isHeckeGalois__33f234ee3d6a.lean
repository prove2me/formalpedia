-- Prove2me | Theorems.hex_c1.hex_0b.Thm_P2M_GlobalTheory_T_isHeckeGaloisQ_of_isHeckeGalois__33f234ee3d6a
-- name    : P2M_GlobalTheory_T_isHeckeGaloisQ_of_isHeckeGalois__33f234ee3d6a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:52:31.193796+00:00
-- url     : https://prove2.me/theorems/c10bb302-565d-5ed4-8c0d-de6bb655629e
-- title:
--   P2 M Global Theory T is Hecke Galois Q of is Hecke Galois  33f234ee3d6a: P2 M Global Theory T is Hecke Galois Q of is Hecke Galois  33f234ee3d6a
-- statement:
--   The P2 M Global Theory T is Hecke Galois Q of is Hecke Galois  33f234ee3d6a construction uses the P2 M Global Theory T is Hecke Galois Q of is Hecke Galois  33f234ee3d6a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsHeckeGaloisQOfIsHeckeGaloisStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsHeckeGaloisQOfIsHeckeGaloisStatement.lean#L8-L9

import Mathlib
import Definitions.hex_b6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsHeckeGaloisQOfIsHeckeGalois
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_05.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsHeckeGaloisQOfIsHeckeGaloisStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_isHeckeGaloisQ_of_isHeckeGalois__33f234ee3d6a : ∀ (D : D7) (i : D.nd.Loc) (x : D.nd.X i) (r : Formalism.ConjugateSelfDual.G D.host.E D.nd.Om →* GL (Fin D.R.nV) (D.nd.O i)), IsHeckeGalois D.nd i x r → SumRepresentations.At.IsHeckeGaloisQ D.nd D.naut i x (mapRep (iotaOQ D.nd D.naut i) r) := by sorry

alias «GlobalTheory».«T».«isHeckeGaloisQ_of_isHeckeGalois'» := P2M_GlobalTheory_T_isHeckeGaloisQ_of_isHeckeGalois__33f234ee3d6a
