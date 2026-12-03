-- Prove2me | Theorems.hex_9a.hex_80.Thm_GlobalTheory_AutInhab_hasSignature_inst
-- name    : GlobalTheory.AutInhab.hasSignature_inst
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:00:06.711448+00:00
-- url     : https://prove2.me/theorems/9a8074b0-b040-597a-a622-666e90253ba4
-- title:
--   Aut Inhab: has Signature inst
-- statement:
--   The Aut Inhab construction uses the has Signature inst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsFrameOfHasSignature.lean#L250-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsFrameOfHasSignature.lean#L250-L252

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_d5.hex_a1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AdelstabL
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_13.hex_f0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureExists
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_cc.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImportsBisExtra
import Definitions.hex_ec.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InclEIntMem
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain Formalism.MainNotions.S Formalism.UG
open scoped TensorProduct
open GlobalTheory GlobalTheory.AutInhab

theorem GlobalTheory.AutInhab.hasSignature_inst (I : AutInst) (v : InfinitePlace I.F) :
    HasSignature (I.J.map (I.φ v)) (I.pAt v) (I.qAt v) := by sorry
