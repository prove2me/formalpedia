-- Prove2me | Theorems.hex_ad.hex_1b.Thm_P2M_GlobalTheory_EtC_GmStep_KillColim_spMap_comp__4560b24bbcc9
-- name    : P2M_GlobalTheory_EtC_GmStep_KillColim_spMap_comp__4560b24bbcc9
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:56:26.522488+00:00
-- url     : https://prove2.me/theorems/ad1b3e74-72d2-50d3-b79c-f013a37c613d
-- title:
--   P2 M Global Theory Et C Gm Step Kill Colim sp Map comp  4560b24bbcc9: P2 M Global Theory Et C Gm Step Kill Colim sp Map comp  4560b24bbcc9
-- statement:
--   The P2 M Global Theory Et C Gm Step Kill Colim sp Map comp  4560b24bbcc9 construction uses the P2 M Global Theory Et C Gm Step Kill Colim sp Map comp  4560b24bbcc9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaurentClassVanishesFinitelyGeneratedSubalgebra.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaurentClassVanishesFinitelyGeneratedSubalgebra.lean#L35-L37

import Mathlib
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_62.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyTwistedFilteredColimitContinuityStatement
import Definitions.hex_e9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralStrictHenselianAcyclicFinitary
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentClassVanishesFinitelyGeneratedSubalgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC GlobalTheory.EtC.GmStep
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.GmStep GlobalTheory.EtC.GmStep.KillColim

theorem P2M_GlobalTheory_EtC_GmStep_KillColim_spMap_comp__4560b24bbcc9 {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    spMap g ≫ spMap f = spMap (g.comp f) := by sorry

alias «GlobalTheory».«EtC».«GmStep».«KillColim».«spMap_comp'» := P2M_GlobalTheory_EtC_GmStep_KillColim_spMap_comp__4560b24bbcc9
