-- Prove2me | Theorems.hex_4d.hex_2b.Thm_GlobalTheory_KerT_PAll_rho_mem_valAt
-- name    : GlobalTheory.KerT.PAll.rho_mem_valAt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:28:35.424351+00:00
-- url     : https://prove2.me/theorems/4d2b6bb5-96c0-5d9d-969c-4554f4f8a663
-- title:
--   PAll: rho mem val At
-- statement:
--   The PAll construction uses the rho mem val At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/PTermOfStd.lean#L73-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/PTermOfStd.lean#L73-L79

import Mathlib
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_3b.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BelowFiniteNonempty
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_d1.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SubstitutionAdjoint
import Definitions.hex_5f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnitaryCarries
import Definitions.hex_4b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PTermOfStd
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.KerT
noncomputable section
open GlobalTheory GlobalTheory.KerT GlobalTheory.KerT.PAll
variable {X : Fields} {n : ℕ}

theorem GlobalTheory.KerT.PAll.rho_mem_valAt (w : HeightOneSpectrum (𝓞 X.K)) (lam : X.Tau → DomWeight n) (γ : UF X.E n)
    (L : Submodule (𝓞 X.E) (Sp X.E n)) (y : VV X.K lam) :
    rhoVr X.emb lam (ufGL X.E n γ) y ∈ valAt w lam (gmap γ.1 L) ↔ y ∈ valAt w lam L := by sorry
