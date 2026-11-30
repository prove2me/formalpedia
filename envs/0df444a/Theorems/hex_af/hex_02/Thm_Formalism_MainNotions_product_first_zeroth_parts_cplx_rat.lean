-- Prove2me | Theorems.hex_af.hex_02.Thm_Formalism_MainNotions_product_first_zeroth_parts_cplx_rat
-- name    : Formalism.MainNotions.product_first_zeroth_parts.cplx_rat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:34:31.144752+00:00
-- url     : https://prove2.me/theorems/af02d6d5-1631-5168-b5e9-f53d0b1f3e88
-- title:
--   product first zeroth parts: cplx rat
-- statement:
--   The product first zeroth parts construction uses the cplx rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/FiniteModelOfAdmissibleTransports.lean#L1988-L1998
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/FiniteModelOfAdmissibleTransports.lean#L1988-L1998

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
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
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
open Formalism.LogVandermondeBounds.product_first_zeroth_parts (pair opU opD nmV nmP trV trP opGs opGsStar opFF diaP diaV)
variable (D : D7) (u : D.what₂.Word)
attribute [instance] Unf.LcFin
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
attribute [instance] FreeT.XFin FreeT.act
variable {D u}
variable (D u)
variable {D u}

theorem Formalism.MainNotions.product_first_zeroth_parts.cplx_rat (h : (D.fm u).PRat)
    (hb : ∀ x : Vl D u D.R.m,
      (Formalism.HermitianLatticesTheory.majAt (D.fm u).ptLat.b (D.fm u).ptLat.X (InfinitePlace.mk D.what₂.embLL) ((D.fm u).PtL h x)
        ((D.fm u).PtL h x)).re ≤
      ptB D u * (Formalism.HermitianLatticesTheory.majAt ((D.fm u).lat D.R.m).b ((D.fm u).lat D.R.m).X (InfinitePlace.mk D.what₂.embLL) x x).re)
    (x : Vl D u D.R.m) :
    ((D.fm u).ipP (Pt D u ((D.fm u).emb D.R.m x)) (Pt D u ((D.fm u).emb D.R.m x))).re ≤
      ptB D u * ((D.fm u).ipC D.R.m ((D.fm u).emb D.R.m x) ((D.fm u).emb D.R.m x)).re := by sorry
