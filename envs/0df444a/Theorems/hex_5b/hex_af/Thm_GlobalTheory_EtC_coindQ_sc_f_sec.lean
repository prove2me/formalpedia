-- Prove2me | Theorems.hex_5b.hex_af.Thm_GlobalTheory_EtC_coindQ_sc_f_sec
-- name    : GlobalTheory.EtC.coindQ_sc_f_sec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:29:40.275548+00:00
-- url     : https://prove2.me/theorems/5baff4b1-0eb9-55fa-aafe-9c0c912be857
-- title:
--   Et C: coind Q sc f sec
-- statement:
--   The Et C construction uses the coind Q sc f sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCoinductionComplexAugmentationQuasiIso.lean#L112-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCoinductionComplexAugmentationQuasiIso.lean#L112-L115

import Mathlib
import Definitions.hex_d8.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoinductionAugmentationCompDEqZero
import Definitions.hex_4b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafShortComplexExactIffLocallyStatement
import Definitions.hex_78.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeHomSectionsStatement
import Definitions.hex_76.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoinductionComplexAugmentationQuasiIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC
variable {R : Type} [CommRing R]

theorem GlobalTheory.EtC.coindQ_sc_f_sec {S : Type} [CommRing S] (φ : R →+* S) (J : Shv R) (U : Scheme.{0})
    (a : Sec ((restr φ).obj ((coind φ).obj J)) U) :
    Sec.map (coindQ_sc φ J).f a =
      (coindQ_p φ ≫ homOfLin (ModuleCat.CoextendScalars.equiv (liftHom φ) _ a) : _ ⟶ J.obj.obj (op U)) := by sorry
