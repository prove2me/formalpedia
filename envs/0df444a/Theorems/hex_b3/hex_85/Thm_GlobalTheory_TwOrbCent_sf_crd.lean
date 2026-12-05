-- Prove2me | Theorems.hex_b3.hex_85.Thm_GlobalTheory_TwOrbCent_sf_crd
-- name    : GlobalTheory.TwOrbCent.sf_crd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T19:04:40.821858+00:00
-- url     : https://prove2.me/theorems/b385f076-2f45-5b0c-a374-b4cc63f08a07
-- title:
--   Tw Orb Cent: sf crd
-- statement:
--   The Tw Orb Cent construction uses the sf crd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedCentralizerEqMapNormOneTorus.lean#L197-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedCentralizerEqMapNormOneTorus.lean#L197-L203

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_44.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulHomInjective
import Definitions.hex_7f.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SesqAsym
import Definitions.hex_7a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerEqMapNormOneTorus
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.TwOrbCent
open GlobalTheory.UnitLemma GlobalTheory.TwOrbLat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {w : Pl E} {K : UQ}
  (e : K.E ≃+* w.adicCompletion E) {a : ℕ} {B : InvAlg K} (b : Module.Basis (Fin a) K.E B.A)

theorem GlobalTheory.TwOrbCent.sf_crd (c : w.adicCompletion E →+* w.adicCompletion E) (he : ∀ x, e (K.c x) = c (e x))
    (G : Matrix (Fin a) (Fin a) (w.adicCompletion E)) (β : B.A) (hG : ∀ i j, G i j = e (B.herm β (b i) (b j)))
    (y z : B.A) : sf c G (crd e b y) (crd e b z) = e (B.herm β y z) := by sorry
