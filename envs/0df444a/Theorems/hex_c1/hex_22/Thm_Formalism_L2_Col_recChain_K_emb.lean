-- Prove2me | Theorems.hex_c1.hex_22.Thm_Formalism_L2_Col_recChain_K_emb
-- name    : Formalism.L2.Col.recChain_K_emb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T22:11:11.057041+00:00
-- url     : https://prove2.me/theorems/c1221f8f-49dd-5b9b-9cc2-5aac5855b64c
-- title:
--   Col: rec Chain K emb
-- statement:
--   The Col construction uses the rec Chain K emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/Record.lean#L1692-L1716
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/Record.lean#L1692-L1716

import Mathlib
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalRingCardinality_DataForms
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_24.hex_d0.Def_Formalism_LocalToGlobal_Columns_AdjointFrobeniusPreservesRamified
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_c5.hex_03.Def_Formalism_LocalToGlobal_Columns_InputsLemmas
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_6a.hex_e2.Def_Formalism_LocalToGlobal_Columns_DGamAut
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_78.hex_93.Def_Formalism_LocalToGlobal_Columns_Record
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs}

theorem Formalism.L2.Col.recChain_K_emb (hX : X.Ok) (σ₀ : X.K →+* ℂ) (G : ChainGlob W σ₀) (u : Pr.Word) (A : ChainArg W Λ G u) (i : ℕ)
    (φ : (stepGSD W Λ u i).EqFun) :
    (recChain hX σ₀ G u A).K i ((stepEv W Λ σ₀ G.hσ u i).emb φ) =
      (stepEv W Λ σ₀ G.hσ u (i + 1)).emb ((A.kk i).op (stepOk W Λ hX u i) φ) := by sorry
