-- Prove2me | Theorems.hex_93.hex_f0.Thm_GlobalTheory_SEquivOfRat_sequiv_of_rat
-- name    : GlobalTheory.SEquivOfRat.sequiv_of_rat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:04:29.745304+00:00
-- url     : https://prove2.me/theorems/93f00150-610f-456d-a194-763c5a5233ad
-- title:
--   SEquiv Of Rat: sequiv of rat
-- statement:
--   The SEquiv Of Rat construction uses the sequiv of rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialUnitaryKottwitzEquivalence.lean#L16-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialUnitaryKottwitzEquivalence.lean#L16-L46

import Mathlib
import Definitions.hex_3a.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EmbGLMemRealSU_dd53fabb718cd1c0
import Definitions.hex_39.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryKottwitzEquivalence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.SEquivOfRat
open Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol IsDedekindDomain

theorem GlobalTheory.SEquivOfRat.sequiv_of_rat {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (G : Matrix (Fin r) (Fin r) E)
    (L : Set (Fin r → E)) (s s' M : Matrix (Fin r) (Fin r) (GlobalTheory.AdLat.RA (maximalRealSubfield E) E))
    (γ : Matrix (Fin r) (Fin r) E) (hs : GlobalTheory.SUVol.IsSA G s) (hs' : GlobalTheory.SUVol.IsSA G s')
    (hM : GlobalTheory.UCls.IsKM (IsCMField.complexConj E) G L 1 M)
    (h : s' * M = GlobalTheory.UCls.ratM (maximalRealSubfield E) γ * s) (hγ : γ.det = 1) :
    GlobalTheory.SUVol.SEquiv G L 1 s' s := by sorry
