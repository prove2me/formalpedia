-- Prove2me | Theorems.hex_ab.hex_85.Thm_Formalism_MainNotions_N_KFin_u_I
-- name    : Formalism.MainNotions.N.KFin.u_I
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:40:40.851355+00:00
-- url     : https://prove2.me/theorems/ab855360-95f3-5e0c-96a0-fbfaecb8fe25
-- title:
--   KFin: u I
-- statement:
--   The KFin construction uses the u I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/MemImageOfTensorSum.lean#L391-L395
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/MemImageOfTensorSum.lean#L391-L395

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
import Definitions.hex_c1.hex_3a.Def_Formalism_AdmissibleDesigns_MemImageOfTensorSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KFin
open Formalism.NG
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.RepresentationBoundsCohomology.FIN ReciprocityTheory.Gal
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) (δO : D.nd.O i)

theorem Formalism.MainNotions.N.KFin.u_I (l : K.Col i dc) (hU : UnrHom i dc l) : ∀ g ∈ Icol i dc l, u i dc l (g : D.nd.Om ≃ₐ[D.host.E] D.nd.Om) = 0 := by sorry
