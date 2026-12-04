-- Prove2me | Theorems.hex_ce.hex_52.Thm_GlobalTheory_GO_spKer_colTo_eq_colCpl
-- name    : GlobalTheory.GO.spKer_colTo_eq_colCpl
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:17:11.245276+00:00
-- url     : https://prove2.me/theorems/ce52d0dd-cf00-5a3c-b0c1-7e79a4cda03f
-- title:
--   GO: sp Ker col To eq col Cpl
-- statement:
--   The GO construction uses the sp Ker col To eq col Cpl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/SpKerColToEqColCpl.lean#L212-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/SpKerColToEqColCpl.lean#L212-L238

import Mathlib
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TrueWtAddSSNonneg
import Definitions.hex_5a.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumFibreEqSumOrbits
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_2f.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SpKerColToEqColCpl
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GO
open NumberField Formalism.L2.Col Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker
variable {K : Type} [Field K] [NumberField K] [StarRing K]
attribute [instance] MemOn.grpG MemOn.actD

theorem GlobalTheory.GO.spKer_colTo_eq_colCpl {F : ℕ → GFam K} {n m : ℕ} (hm : m = n + 2) (hF : ∀ i, (F i).Ok) {b : (F (n + 1)).β}
    {Y : Cpl ((F (n + 1)).mem b)} {T : MemOn (F m)} (kk : KerFam F)
    (k1 : ∀ al : (F n).β, ClsKer ((F n).mem al) (MemOn.pairs (F (n + 1)) b Y).gsd) (k2 : ClsKer (MemOn.pairs (F (n + 1)) b Y).gsd T.gsd)
    (hS : ∀ i, (spFam F n m (MemOn.pairs (F (n + 1)) b Y) T i).Ok) {S₁ : GSD K}
    (A : ∀ al : (F n).β, CplKer ((F n).mem al) ((F (n + 1)).mem b) S₁ Y) (til : S₁.D → T.D) (e : (F m).V →ₗ[K] S₁.V)
    (h1 : ∀ al d₀ (d : Y.Pts), (A al).k1 d₀ d.1.1 d.1.2 = (k1 al).k d₀ d)
    (h2 : ∀ al (d : Y.Pts) d₁, (A al).k2 d.1.1 d.1.2 d₁ = e ∘ₗ k2.k d (til d₁)) (φ : (F 0).Forms) (h : m = m) (d₁ : S₁.D) :
    e (((spKer kk k1 k2).colTo hS m (spIn n m _ T 0 φ) (.top h)).1 (til d₁)) = (colCpl kk hF n A (hF (n + 1) b) φ).1 d₁ := by sorry
