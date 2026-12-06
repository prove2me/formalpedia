-- Prove2me | Theorems.hex_9f.hex_6b.Thm_MRW20_shield_reset
-- name    : MRW20.shield_reset
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-13T22:22:26.191765+00:00
-- url     : https://prove2.me/theorems/9f6b78d5-b2c9-4c7e-8984-b7a228a29591
-- title:
--   Case B of the Shield-lemma induction: reset dichotomy and Claim R continued
-- statement:
--   Let $P$ and the shield $(i,j,k)$ be as in Claim 3.13, and assume its
--   conclusion. Write $w=\overrightarrow{P_iP_j}$ and $\hat r$ for the route of Claim 3.13. Assume a *common
--   route*: a sequence of tiles $R$ whose positions are exactly $\hat r$, such that every tile of $R$ at the
--   position of some $P_r$ ($i<r\le k$) has $P_r$'s type, every tile of $R$ at the position of some $P_r-w$
--   ($j<r\le k$) has $P_r$'s type, and both $P_0\cdots P_iR$ and $P_0\cdots P_j(R+w)$ are producible paths
--   (seed-anchored). Let $m_0$ be a dominant index. Then two statements hold.
--
--   * **(Lemma A, reset dichotomy.)** For every ordinary state of the §3.3 induction with middle index $m$
--     and every extremal contact moving to a middle index $m'>m$ (case B): $P$ pumps with vector $w$, or
--     there is an ordinary state at middle index $m'$, or a special state at $m'$, or the contact has the
--     Claim-R pattern: the extremal contact is $P_u+w=P_v$ (source index $u$ of the state, multiplicity $1$,
--     target $m'=v$), $m<v$, and no position $P_b+w$ with $m<b<v$ lies on $P_{i+1..k}$. (A contact is
--     $P_a+t\,w=P_{m'}$ with $u\le a\le m$, $t\ge1$, $i<m'\le k$; the extremal one maximises $a$, then $t$.)
--   * **(Claim R continued.)** In the Claim-R pattern, **if some higher contact exists** (some
--     $P_b+q\,w$, $m<b\le v$, $q\ge2$, is a position of $P_{i+1..k}$): $P$ pumps with vector $w$, or there is
--     an ordinary state whose middle index is $>v$, or there is a special state. The statement gives no
--     bound on the special state's index.
--
--   The remaining branch of the Claim-R pattern, no higher contact, is not part of this node: the source
--   closes it by the separate lemma `IsShield.claimR_pump` (a pump), and `IsShield.caseBReset_of` assembles
--   the full case-B step from the two parts above and that lemma. This node is therefore the two geometric
--   components of case B, not the whole case-B reset.
--
--   *Formalization Note.* The printed case-B argument is replaced by a proved contact
--   analysis (errata S24, S25, S40–S42, S51). Lemma A and Claim R continued are the repaired steps; the
--   printed Lemma B.1 that the paper cites is not used. The predicates are those of the
--   definition layer (`ResetDichotomy`, `ClaimRContinue`, `CommonRoute`, `IsDominant`,
--   `NoIntermediateContact`, `NoHigherContact`). The common route is the no-conflict branch of row 34
--   (`TwoWay.common_route_or_conflict`); its two seed-anchored lifts are hypotheses here and are discharged
--   there. No `¬FragilePath` premise is needed (`ResetPartsFullStatement` is the premise-free form of
--   `ResetPartsStatement`).
-- source:
--   P.-É. Meunier, D. Regnault, D. Woods, The program-size complexity of self-assembled paths, STOC 2020, https://arxiv.org/abs/2002.04012, Proof of Lemma 3.1, Section 3.3, case B of the induction. Lean source: github.com/xiangyazi24/tile at commit 6908db9385738a95b98fe98a5c1a4536b898e1aa, Tile.MRW20.resetPartsFullStatement (Tile/MRW20/ResetClaimR.lean).

import Definitions.hex_8a.hex_66.Def_Tile_ATAM_System
import Definitions.hex_a4.hex_e4.Def_Tile_ATAM_Paths_Typed
import Definitions.hex_b5.hex_db.Def_Tile_ATAM_Glue
import Definitions.hex_a3.hex_ca.Def_Tile_ATAM_Paths_Anchored
import Definitions.hex_b4.hex_d2.Def_Tile_MRW20_Shield
import Definitions.hex_c3.hex_fc.Def_Tile_MRW20_RouteRegion
import Definitions.hex_60.hex_fb.Def_Tile_MRW20_CaseBReset
import Definitions.hex_1a.hex_6c.Def_Tile_MRW20_Dominant
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MRW20
theorem shield_reset.{u} {Label : Type u} [DecidableEq Label] :
    ∀ (S : Tile.ATAM.System 2 Label), S.TemperatureOne →
      ∀ (parent : Tile.ATAM.Paths.Node 2 (Tile.ATAM.GluePort Label))
        (P : Tile.ATAM.Paths.TypedPath 2 S.glue.interactionLaw),
        Tile.ATAM.Paths.SeedAnchored S parent P →
        ∀ (i j k : ℕ) (h : Tile.MRW20.IsShield S P i j k), P.nodes.length = k + 2 → j < k →
          Tile.MRW20.Route.TranslatedRouteInD h → Tile.MRW20.CommonRoute h →
          ∀ (m₀ : ℕ), Tile.MRW20.IsDominant P i j k m₀ →
            Tile.MRW20.ResetDichotomy h m₀ ∧ Tile.MRW20.ClaimRContinue h m₀ := by sorry
end MRW20
