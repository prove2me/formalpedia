-- Prove2me | Theorems.hex_b9.hex_f4.Thm_GlobalTheory_EtC_SecGlueLoc_isSheaf_forget
-- name    : GlobalTheory.EtC.SecGlueLoc.isSheaf_forget
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:15:46.418025+00:00
-- url     : https://prove2.me/theorems/b9f4e094-29db-5b9b-9ffe-328f941cada8
-- title:
--   Sec Glue Loc: is Sheaf forget
-- statement:
--   The Sec Glue Loc construction uses the is Sheaf forget property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSheafSectionsGlueOfLocallyUnique.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSheafSectionsGlueOfLocallyUnique.lean#L10-L13

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_be.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsGlueOfLocallyUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.SecGlueLoc

theorem GlobalTheory.EtC.SecGlueLoc.isSheaf_forget {R : Type} [CommRing R] (F : Shv R) :
    Presieve.IsSheaf Scheme.etaleTopology (F.obj ⋙ forget (ModuleCat.{1} (ULift.{1} R))) := by sorry
