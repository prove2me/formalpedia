-- Prove2me | Theorems.hex_59.hex_ca.Thm_Formalism_MainNotions_G_CmpJ_PStabEq_locHypC_of
-- name    : Formalism.MainNotions.G.CmpJ.PStabEq.locHypC_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:43:33.494249+00:00
-- url     : https://prove2.me/theorems/59ca294d-a450-5343-b7f3-04cfcee1ab4a
-- title:
--   PStab Eq: loc Hyp C of
-- statement:
--   The PStab Eq construction uses the loc Hyp C of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/PStabEq.lean#L310-L330
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/PStabEq.lean#L310-L330

import Definitions.hex_f6.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_KerLabelsMu
import Definitions.hex_d1.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_StepIn
import Definitions.hex_1c.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_LocCore
import Definitions.hex_7b.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ColSpanMap
import Definitions.hex_cd.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NatActRVtupR
import Definitions.hex_e9.hex_90.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsOrb
import Definitions.hex_3d.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_PStabEq
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PStabEq
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.Herm.Herm0 D} {u : D.what₂.Word} {w : D.what₂.places.Pl}
  {hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {Fl : Fills (D.gat u w hg)} {Lv : Levels Fl} {i : ℕ}
  (hi : i + 1 ≤ D.R.m) {cmp : Type} [Fintype cmp] {em : cmp → Lv.compS i}
  {Lb : Submodule (𝓞 D.host.E) (Fin (D.sp.X (i + 1)).rank → D.host.E)}
  {Uloc : ∀ v : HeightOneSpectrum (𝓞 D.host.F),
    Subgroup (GL (Fin (D.sp.X (i + 1)).rank) (D.host.E ⊗[D.host.F] v.adicCompletion D.host.F))}
  {ψ : awayG D.sp.cm.sig (D.sp.X (i + 1)).gram Uloc (D.what₂.places.resChar w) →* (D.gat u w hg).Oˣ}
  {eps : UJ (D.sp.cm.sig : D.host.E →+* D.host.E) (D.sp.X (i + 1)).gram →* (D.gat u w hg).Oˣ}
  (t : GChartTie (X.g u w hg) Lv i em (D.sp.X (i + 1)).gram Lb Uloc ψ eps)
  (B : GL (Fin (D.sp.X (i + 1)).rank) D.host.E)
  {T : ℕ} {bad : Set (HeightOneSpectrum (𝓞 D.host.F))}
  (S : StepLevel D.host.F D.host.E (sigD D) (gramN D (i + 1) hi) T D.R.f bad)

theorem Formalism.MainNotions.G.CmpJ.PStabEq.locHypC_of {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))} {p : ℕ} {G : GAtP p}
    {k : ℕ} (hk : k = n) (A : LocAt F E n G) (S : StepLevel F E σ J T f bad) (B0 : GL (Fin k) E) (hB : A.B = reGL hk E B0)
    (Uloc0 : ∀ v : HeightOneSpectrum (𝓞 F), Subgroup (GL (Fin k) (E ⊗[F] v.adicCompletion F)))
    (hU : ∀ v, S.Uloc v = (Uloc0 v).map (reGL hk _).toMonoidHom)
    (h0 : ∀ v (x : GL (Fin k) (E ⊗[F] (A.pl v).1.adicCompletion F)), x ∈ Uloc0 (A.pl v).1 →
      (∀ a b, (((bc (A.phE v) B0)⁻¹ * bc (A.ph v) x * bc (A.phE v) B0 : GL (Fin k) _) : Matrix (Fin k) (Fin k) _) a b ∈
        (A.pl v).1.adicCompletionIntegers F) ∧
      ∀ a b, ((((bc (A.phE v) B0)⁻¹ * bc (A.ph v) x * bc (A.phE v) B0)⁻¹ : GL (Fin k) _) : Matrix (Fin k) (Fin k) _) a b ∈
        (A.pl v).1.adicCompletionIntegers F) : LocHypC S A := by sorry
