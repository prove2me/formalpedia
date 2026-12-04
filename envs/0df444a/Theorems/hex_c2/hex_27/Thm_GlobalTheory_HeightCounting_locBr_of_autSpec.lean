-- Prove2me | Theorems.hex_c2.hex_27.Thm_GlobalTheory_HeightCounting_locBr_of_autSpec
-- name    : GlobalTheory.HeightCounting.locBr_of_autSpec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:26:34.046194+00:00
-- url     : https://prove2.me/theorems/c2271eb2-855f-550c-b9c6-6f3fd4026356
-- title:
--   Height Counting: loc Br of aut Spec
-- statement:
--   The Height Counting construction uses the loc Br of aut Spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocBrOfAutSpec.lean#L12-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocBrOfAutSpec.lean#L12-L38

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_ab.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocBrOfAutSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.HeightCounting.locBr_of_autSpec : ∀ (D : D7) (cf : CharFrame D) (jE : D.host.E →+* Qb) (A : SideA D cf jE) (M : MtFam D) (C : NChoice D) (tup : D.what₂.Tup → Fin D.R.m → HChar D.host.E), ∀ (big : D.what₂.places.Pl → Finset ℂ) (X : LocNd (lay0 D)) (T : LocTw X) (Sp : NdSpec A.pl M C big X T), ∀ (Y : LocAut X) (Cb : LocBC Y), AutSpec A M tup Sp.iq Y Cb → ∃ Br : LocBr Y, Br.nbr = Sp.nbr := by sorry
