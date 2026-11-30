-- Prove2me | Theorems.hex_ad.hex_97.Thm_GlobalTheory_LamTieWeak_isLamTie0_of_isLamTie
-- name    : GlobalTheory.LamTieWeak.isLamTie0_of_isLamTie
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:24:57.428824+00:00
-- url     : https://prove2.me/theorems/ad97f760-7bc7-5ec2-8d80-e86ffb467de1
-- title:
--   Lam Tie Weak: is Lam Tie0 of is Lam Tie
-- statement:
--   The Lam Tie Weak construction uses the is Lam Tie0 of is Lam Tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsLamTie0OfIsLamTie.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsLamTie0OfIsLamTie.lean#L36-L41

import Mathlib
import Definitions.hex_57.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAuxiliaryHeckeCharacter
import Definitions.hex_b6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLamTie0OfIsLamTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions Formalism.FrobeniusOrbits Formalism.L2.Host GlobalTheory.CMVal GlobalTheory.ToricDenom GlobalTheory.LamTie
open GlobalTheory GlobalTheory.LamTieWeak
variable {D : D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}

theorem GlobalTheory.LamTieWeak.isLamTie0_of_isLamTie : ∀ (D : D7) (N : NData D.R D.host D.what₂) (X : NTw D.R D.host D.what₂ D.LL0 N) (Z : LamDat D),
    IsLamTie X Z → IsLamTie0 X Z := by sorry
