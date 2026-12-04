-- Prove2me | Theorems.hex_a8.hex_f8.Thm_GlobalTheory_AutInhab_exists_host_signature
-- name    : GlobalTheory.AutInhab.exists_host_signature
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:02:26.048989+00:00
-- url     : https://prove2.me/theorems/a8f8423d-fe63-54bf-b89f-f5ea26366e0a
-- title:
--   Aut Inhab: exists host signature
-- statement:
--   The Aut Inhab construction uses the exists host signature property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsFrameOfHasSignature.lean#L386-L390
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsFrameOfHasSignature.lean#L386-L390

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

theorem GlobalTheory.AutInhab.exists_host_signature (R : Formalism.BasicNotions.Ranks) (H : Formalism.BasicNotions.Host R) (p q : ℕ) :
    ∃ I : AutInst, @LiesOver I H.F H.E _ _ H.cmStar _ ∧ I.n = p + q ∧ ∀ v, I.pAt v = p ∧ I.qAt v = q := by sorry
