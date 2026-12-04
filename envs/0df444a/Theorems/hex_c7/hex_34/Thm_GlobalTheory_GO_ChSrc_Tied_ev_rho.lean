-- Prove2me | Theorems.hex_c7.hex_34.Thm_GlobalTheory_GO_ChSrc_Tied_ev_rho
-- name    : GlobalTheory.GO.ChSrc.Tied.ev_rho
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:16:51.394807+00:00
-- url     : https://prove2.me/theorems/c734f965-db8c-5b7d-a579-94bb8a712b78
-- title:
--   Tied: ev rho
-- statement:
--   The Tied construction uses the ev rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/TrueWtAddSSNonneg.lean#L401-L408
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/TrueWtAddSSNonneg.lean#L401-L408

import Mathlib
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalRingCardinality_DataForms
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TrueWtAddSSNonneg
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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
open NumberField Formalism.L2.Col Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Forms
open GlobalTheory.GO.ChSrc
variable {X : Fields} {R : Ranks} (A : ChSrc X R) (σ : X.K →+* ℂ)
variable {A}

theorem GlobalTheory.GO.ChSrc.Tied.ev_rho {hc : X.Tau → HCParam R} (h : A.Tied hc) (i : ℕ) (hi : i ≤ R.m) (b : (A.F i).β) :
    ∃ (u : (A.F i).G b →* UF X.E (R.N i)) (χ : (A.F i).G b →* X.Kˣ), ∀ g x (y y' : Fr X σ (R.N i)),
      IsTr (atInf (embAt σ X.emb) (ufGL X.E (R.N i) (u g) : Matrix (Fin (R.N i)) (Fin (R.N i)) X.E)) y' y →
        A.ev σ i ((A.F i).ρ b g x) y = σ (χ g : X.Kˣ) * A.ev σ i x y' := by sorry
