-- Prove2me | Theorems.hex_aa.hex_f5.Thm_Formalism_L2_G_Cmp_CmpTie_val_rat
-- name    : Formalism.L2.G.Cmp.CmpTie.val_rat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:22:55.589233+00:00
-- url     : https://prove2.me/theorems/aaf5f7db-36f0-530c-b296-13f6a746facf
-- title:
--   Cmp Tie: val rat
-- statement:
--   The Cmp Tie construction uses the val rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ValRat.lean#L86-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ValRat.lean#L86-L91

import Definitions.hex_ef.hex_f6.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MapNatActR
import Definitions.hex_37.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_CastGLApply
import Definitions.hex_2a.hex_37.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ValRat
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
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {F E}
variable {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {Tau : Type} [Fintype Tau] {LL : Type} [Field LL] {p : ℕ}

theorem Formalism.L2.G.Cmp.CmpTie.val_rat {S : StepLevel F E σ J T f bad} {emb : Tau → E →+* ℂ} {embLL : LL →+* ℂ} {tE : Tau → E →+* LL}
    {G : GAtP p} {e : LL →+* G.Kf} {A : LocAt F E n G} {pos : (Σ v : Fin G.P.nV, Fin (G.P.n' v)) ≃ Tau}
    {V cls : Type} {embV : V → cls → Frames (gramC J emb) → ℂ} {yc : cls → UPts σ J (FiniteAdeleRing (𝓞 F) F)}
    {cmp : V → G.Fn} (K : CmpTie S emb embLL tE G e A pos embV yc cmp) (x : V) (i : G.comp) (L : G.P.Tup)
    (hL : G.P.IsLatTup L) : cmp x i L ∈ Set.range (MvPolynomial.map e : XR G.P LL → G.P.Xsp) := by sorry
