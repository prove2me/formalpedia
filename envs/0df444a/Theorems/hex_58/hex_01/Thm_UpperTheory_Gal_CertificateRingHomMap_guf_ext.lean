-- Prove2me | Theorems.hex_58.hex_01.Thm_UpperTheory_Gal_CertificateRingHomMap_guf_ext
-- name    : UpperTheory.Gal.CertificateRingHomMap.guf_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:33:11.713716+00:00
-- url     : https://prove2.me/theorems/580110e4-07a2-538d-8cbe-81558a362fd4
-- title:
--   Certificate Ring Hom Map: guf ext
-- statement:
--   The Certificate Ring Hom Map construction uses the guf ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/InvTMemSim.lean#L56-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/InvTMemSim.lean#L56-L57

import Mathlib
import Definitions.hex_28.hex_a4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_CentralEig2
import Definitions.hex_80.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_InvTMemSim
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefU GlobalTheory.PRep Formalism.L2.Host GlobalTheory.HeckeGal
open GlobalTheory.LFun (KGL IsSatVecGL heckeVec satEig)
open GlobalTheory.CongL (SatU)
open GlobalTheory.Cong (Apart)
open scoped Classical
open UpperTheory UpperTheory.Gal UpperTheory.Gal.CertificateRingHomMap
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem UpperTheory.Gal.CertificateRingHomMap.guf_ext {g g' : GUf E n} (h1 : sim g = sim g') (h2 : ∀ w, comp w g = comp w g') : g = g' := by sorry
